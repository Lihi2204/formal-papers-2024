module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Il'yn, A. V. Kopyev, V. A. Sirota, K.
   P. Zybin, "Stochastic identities for random isotropic fields", arXiv:2409.04131 (v1),
   https://arxiv.org/abs/2409.04131, DOI: https://doi.org/10.1103/PhysRevFluids.10.L022602.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04131.StochasticIdentities

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Functional Independence of Table 1 Integrands and Continuous vs. Discrete Symmetry

Complete formalization of the linear/functional independence claims (L255–L269) and the
continuous-vs.-discrete symmetry separation remark (L244–L248) in Section 4 of A. S. Il'yn,
A. V. Kopyev, V. A. Sirota, and K. P. Zybin, *Stochastic identities for random isotropic fields*
(`arXiv:2409.04131v1`, *Phys. Rev. Fluids* 10, L022602):

1. **Linear independence of the five 3D Table 1 integrands**
   (`table1Integrands_linearIndependent_nonsingular`, `table1Integrands_linearIndependent`): the
   five integrands of Table 1 are linearly independent over `ℝ`, even on the open locus of
   nonsingular matrices `{A | A.det ≠ 0}`.
2. **Functional independence under coordinate-frame rotation**
   (`rotated_table1Integrand213_notMem_span_nonsingular`, `rotated_table1Integrand213_notMem_span`):
   rotating the coordinate frame by `π / 4` in the `(1, 2)` plane produces an integrand outside
   the linear span of the five unrotated Table 1 integrands.
3. **Continuous vs. discrete symmetry separation** (`IsAxisPermInvariantMatrixLaw`,
   `exists_axisPermInvariantMatrixLaw_table1_fails`): invariance under discrete coordinate-axis
   permutations (`S_d`) alone does not imply Eq. (8) or `O(3)` isotropy.

## Source correspondence

* `png-PRFluids-Let_2024_invariants_v-arx.tex` (`arXiv:2409.04131v1`, Section 4):
  - L244–L248 -> `IsAxisPermInvariantMatrixLaw`,
    `IsIsotropicMatrixLaw.isAxisPermInvariantMatrixLaw`,
    `exists_axisPermInvariantMatrixLaw_table1_fails`
  - L255–L269 -> `table1Integrands`, `table1Integrands_linearIndependent_nonsingular`,
    `table1Integrands_linearIndependent`, `rotated_table1Integrand213_notMem_span_nonsingular`,
    `rotated_table1Integrand213_notMem_span`

## Formalization Notes

None.
-/

public section

open scoped Matrix BigOperators ENNReal
open MeasureTheory

namespace Papers.arxiv_2409_04131

/-! ### 1. Linear and functional independence of Table 1 integrands (L255–L269) -/

section Independence

/-- The 5-tuple of 3D Table 1 integrands `(132, 213, 321, 231, 312)`. -/
noncomputable def table1Integrands : Fin 5 → Matrix (Fin 3) (Fin 3) ℝ → ℝ :=
  ![table1Integrand132, table1Integrand213, table1Integrand321,
    table1Integrand231, table1Integrand312]

theorem table1Integrands_def :
    table1Integrands =
      ![table1Integrand132, table1Integrand213, table1Integrand321,
        table1Integrand231, table1Integrand312] := by
  rw [table1Integrands]

private def diag3 (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![a, b, c]

private lemma diag3_det (a b c : ℝ) : (diag3 a b c).det = a * b * c := by
  rw [diag3, Matrix.det_diagonal, Fin.prod_univ_three]
  simp [mul_assoc]

private lemma gramMatrix_diag3 (a b c : ℝ) :
    gramMatrix (diag3 a b c) = Matrix.diagonal ![a ^ 2, b ^ 2, c ^ 2] := by
  rw [gramMatrix_def, diag3, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp [sq]

private lemma leadingMinorSqrt_gramMatrix_diag3_one {a b c : ℝ} (ha : 0 ≤ a) :
    leadingMinorSqrt (gramMatrix (diag3 a b c)) 1 (by omega) = a := by
  rw [leadingMinorSqrt_def, gramMatrix_diag3, Matrix.leadingPrincipalMinor_def,
    Matrix.leadingPrincipalSubmatrix_diagonal, Matrix.det_diagonal, Fin.prod_univ_one]
  simp only [Function.comp_apply, Fin.castLE_zero, Matrix.cons_val_zero]
  exact Real.sqrt_sq ha

private lemma leadingMinorSqrt_gramMatrix_diag3_two {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    leadingMinorSqrt (gramMatrix (diag3 a b c)) 2 (by omega) = a * b := by
  rw [leadingMinorSqrt_def, gramMatrix_diag3, Matrix.leadingPrincipalMinor_def,
    Matrix.leadingPrincipalSubmatrix_diagonal, Matrix.det_diagonal, Fin.prod_univ_two]
  simp [← mul_pow, Real.sqrt_sq (mul_nonneg ha hb)]

private lemma leadingMinorSqrt_gramMatrix_diag3_three {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    leadingMinorSqrt (gramMatrix (diag3 a b c)) 3 le_rfl = a * b * c := by
  rw [leadingMinorSqrt_def, gramMatrix_diag3, Matrix.leadingPrincipalMinor_self,
    Matrix.det_diagonal]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  have hsq : a ^ 2 * b ^ 2 * c ^ 2 = (a * b * c) ^ 2 := by ring
  rw [hsq]
  exact Real.sqrt_sq (mul_nonneg (mul_nonneg ha hb) hc)

private lemma rpow_two_real (x : ℝ) : x ^ (2 : ℝ) = x ^ (2 : ℕ) :=
  Real.rpow_natCast x 2

private lemma rpow_neg_two_real {x : ℝ} (hx : 0 ≤ x) : x ^ (-2 : ℝ) = (x ^ (2 : ℕ))⁻¹ := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx, Real.rpow_natCast]

private lemma rpow_neg_three_real {x : ℝ} (hx : 0 ≤ x) : x ^ (-3 : ℝ) = (x ^ (3 : ℕ))⁻¹ := by
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx, Real.rpow_natCast]

private lemma table1Integrand132_diag3 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    table1Integrand132 (diag3 a b c) = b⁻¹ * c := by
  rw [table1Integrand132_def, leadingMinorSqrt_gramMatrix_diag3_one ha.le,
    leadingMinorSqrt_gramMatrix_diag3_two ha.le hb.le,
    leadingMinorSqrt_gramMatrix_diag3_three ha.le hb.le hc,
    rpow_neg_two_real (mul_nonneg ha.le hb.le)]
  field_simp [ha.ne', hb.ne']

private lemma table1Integrand213_diag3 {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    table1Integrand213 (diag3 a b c) = a⁻¹ * b := by
  rw [table1Integrand213_def, leadingMinorSqrt_gramMatrix_diag3_one ha.le,
    leadingMinorSqrt_gramMatrix_diag3_two ha.le hb, rpow_neg_two_real ha.le]
  field_simp [ha.ne']

private lemma table1Integrand321_diag3 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    table1Integrand321 (diag3 a b c) = (a ^ 2)⁻¹ * c ^ 2 := by
  rw [table1Integrand321_def, leadingMinorSqrt_gramMatrix_diag3_one ha.le,
    leadingMinorSqrt_gramMatrix_diag3_two ha.le hb.le,
    leadingMinorSqrt_gramMatrix_diag3_three ha.le hb.le hc,
    rpow_neg_two_real ha.le, rpow_neg_two_real (mul_nonneg ha.le hb.le), rpow_two_real]
  field_simp [ha.ne', hb.ne']

private lemma table1Integrand231_diag3 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    table1Integrand231 (diag3 a b c) = a⁻¹ * b⁻¹ * c ^ 2 := by
  rw [table1Integrand231_def, leadingMinorSqrt_gramMatrix_diag3_two ha.le hb.le,
    leadingMinorSqrt_gramMatrix_diag3_three ha.le hb.le hc,
    rpow_neg_three_real (mul_nonneg ha.le hb.le), rpow_two_real]
  field_simp [ha.ne', hb.ne']

private lemma table1Integrand312_diag3 {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    table1Integrand312 (diag3 a b c) = (a ^ 2)⁻¹ * b * c := by
  rw [table1Integrand312_def, leadingMinorSqrt_gramMatrix_diag3_one ha.le,
    leadingMinorSqrt_gramMatrix_diag3_three ha.le hb hc, rpow_neg_three_real ha.le]
  field_simp [ha.ne']

private lemma table1_linComb_diag3 (w : Fin 5 → ℝ) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    (∑ k : Fin 5, w k * table1Integrands k (diag3 a b c)) =
      w 0 * (b⁻¹ * c) + w 1 * (a⁻¹ * b) + w 2 * ((a ^ 2)⁻¹ * c ^ 2) +
        w 3 * (a⁻¹ * b⁻¹ * c ^ 2) + w 4 * ((a ^ 2)⁻¹ * b * c) := by
  have ht0 : table1Integrands 0 = table1Integrand132 := rfl
  have ht1 : table1Integrands 1 = table1Integrand213 := rfl
  have ht2 : table1Integrands 2 = table1Integrand321 := rfl
  have ht3 : table1Integrands 3 = table1Integrand231 := rfl
  have ht4 : table1Integrands 4 = table1Integrand312 := rfl
  rw [Fin.sum_univ_five, ht0, ht1, ht2, ht3, ht4,
    table1Integrand132_diag3 ha hb hc, table1Integrand213_diag3 ha hb.le,
    table1Integrand321_diag3 ha hb hc, table1Integrand231_diag3 ha hb hc,
    table1Integrand312_diag3 ha hb.le hc]

/-- The five 3D Table 1 integrands are `ℝ`-linearly independent even when restricted to the
open locus `{A : Matrix (Fin 3) (Fin 3) ℝ | A.det ≠ 0}` of nonsingular matrices. -/
theorem table1Integrands_linearIndependent_nonsingular :
    LinearIndependent ℝ
      (fun k : Fin 5 ↦ fun A : {A : Matrix (Fin 3) (Fin 3) ℝ | A.det ≠ 0} ↦
        table1Integrands k A.1) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have heval (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
      (∑ k : Fin 5, w k * table1Integrands k (diag3 a b c)) = 0 := by
    have hdet : (diag3 a b c).det ≠ 0 := by
      rw [diag3_det]
      positivity
    have hpt := congrFun hw ⟨diag3 a b c, hdet⟩
    simpa [Finset.sum_apply, smul_eq_mul] using hpt
  have h1 := heval 1 1 1 (by norm_num) (by norm_num) (by norm_num)
  have h2 := heval 1 1 2 (by norm_num) (by norm_num) (by norm_num)
  have h3 := heval 1 1 3 (by norm_num) (by norm_num) (by norm_num)
  have h4 := heval 1 2 1 (by norm_num) (by norm_num) (by norm_num)
  have h5 := heval 1 2 2 (by norm_num) (by norm_num) (by norm_num)
  rw [table1_linComb_diag3 w (by norm_num) (by norm_num) (by norm_num)] at h1 h2 h3 h4 h5
  norm_num at h1 h2 h3 h4 h5
  have hw0 : w 0 = 0 := by linarith
  have hw1 : w 1 = 0 := by linarith
  have hw2 : w 2 = 0 := by linarith
  have hw3 : w 3 = 0 := by linarith
  have hw4 : w 4 = 0 := by linarith
  intro k
  fin_cases k
  · exact hw0
  · exact hw1
  · exact hw2
  · exact hw3
  · exact hw4

/-- The five 3D Table 1 integrands are `ℝ`-linearly independent as functions on
`Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem table1Integrands_linearIndependent :
    LinearIndependent ℝ table1Integrands := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have hw_sub :
      (∑ k : Fin 5, w k • fun A : {A : Matrix (Fin 3) (Fin 3) ℝ | A.det ≠ 0} ↦
        table1Integrands k A.1) = 0 := by
    ext ⟨A, _⟩
    have hpt := congrFun hw A
    simpa [Finset.sum_apply, smul_eq_mul] using hpt
  exact (Fintype.linearIndependent_iff.mp table1Integrands_linearIndependent_nonsingular)
    w hw_sub

private lemma gramMatrix_rot45_diag3 (a b c : ℝ) :
    let R := adjPlaneRotation (d := 3) ⟨0, by omega⟩ (Real.pi / 4)
    gramMatrix (Rᵀ * diag3 a b c * R) =
      !![(a ^ 2 + b ^ 2) / 2, (b ^ 2 - a ^ 2) / 2, 0;
         (b ^ 2 - a ^ 2) / 2, (a ^ 2 + b ^ 2) / 2, 0;
         0, 0, c ^ 2] := by
  intro R
  have hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    adjPlaneRotation_mem_orthogonalGroup ⟨0, by omega⟩ (Real.pi / 4)
  rw [gramMatrix_conj_orthogonal hR, gramMatrix_diag3]
  have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [R, adjPlaneRotation_def, planeRotation_apply, Matrix.mul_apply,
      Fin.sum_univ_three, hcos, hsin] <;>
    nlinarith [hsq]

private lemma table1Integrand213_rot45_diag3 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let R := adjPlaneRotation (d := 3) ⟨0, by omega⟩ (Real.pi / 4)
    table1Integrand213 (Rᵀ * diag3 a b c * R) = 2 * a * b / (a ^ 2 + b ^ 2) := by
  intro R
  rw [table1Integrand213_def]
  have h1 : leadingMinorSqrt (gramMatrix (Rᵀ * diag3 a b c * R)) 1 (by omega) =
      Real.sqrt ((a ^ 2 + b ^ 2) / 2) := by
    rw [leadingMinorSqrt_def, gramMatrix_rot45_diag3, Matrix.leadingPrincipalMinor_def,
      Matrix.det_fin_one, Matrix.leadingPrincipalSubmatrix_apply]
    simp
  have h2 : leadingMinorSqrt (gramMatrix (Rᵀ * diag3 a b c * R)) 2 (by omega) = a * b := by
    rw [leadingMinorSqrt_def, gramMatrix_rot45_diag3, Matrix.leadingPrincipalMinor_def]
    have hdet :
        (!![(a ^ 2 + b ^ 2) / 2, (b ^ 2 - a ^ 2) / 2, 0;
            (b ^ 2 - a ^ 2) / 2, (a ^ 2 + b ^ 2) / 2, 0;
            0, 0, c ^ 2].leadingPrincipalSubmatrix (by omega : 2 ≤ 3)).det = (a * b) ^ 2 := by
      simp [Matrix.det_fin_two]
      ring
    rw [hdet]
    exact Real.sqrt_sq (mul_nonneg ha.le hb.le)
  rw [h1, h2, rpow_neg_two_real (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have hsum : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  field_simp [hsum]

/-- Rotating the coordinate frame by `π / 4` in the `(1,2)` plane produces an integrand
outside the linear span of the five unrotated Table 1 integrands even on nonsingular matrices. -/
theorem rotated_table1Integrand213_notMem_span_nonsingular :
    let R := adjPlaneRotation (d := 3) ⟨0, by omega⟩ (Real.pi / 4)
    (fun A : {A : Matrix (Fin 3) (Fin 3) ℝ | A.det ≠ 0} ↦
      table1Integrand213 (Rᵀ * A.1 * R)) ∉
    Submodule.span ℝ (Set.range
      (fun k : Fin 5 ↦ fun A : {A : Matrix (Fin 3) (Fin 3) ℝ | A.det ≠ 0} ↦
        table1Integrands k A.1)) := by
  intro R hmem
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨w, hw⟩ := hmem
  have heval (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
      (∑ k : Fin 5, w k * table1Integrands k (diag3 a b c)) =
        2 * a * b / (a ^ 2 + b ^ 2) := by
    have hdet : (diag3 a b c).det ≠ 0 := by
      rw [diag3_det]
      positivity
    have hpt := congrFun hw ⟨diag3 a b c, hdet⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hpt
    rw [hpt]
    exact table1Integrand213_rot45_diag3 (c := c) ha hb
  have h111 := heval 1 1 1 (by norm_num) (by norm_num) (by norm_num)
  have h112 := heval 1 1 2 (by norm_num) (by norm_num) (by norm_num)
  have h113 := heval 1 1 3 (by norm_num) (by norm_num) (by norm_num)
  have h121 := heval 1 2 1 (by norm_num) (by norm_num) (by norm_num)
  have h122 := heval 1 2 2 (by norm_num) (by norm_num) (by norm_num)
  have h141 := heval 1 4 1 (by norm_num) (by norm_num) (by norm_num)
  rw [table1_linComb_diag3 w (by norm_num) (by norm_num) (by norm_num)]
    at h111 h112 h113 h121 h122 h141
  norm_num at h111 h112 h113 h121 h122 h141
  linarith

/-- Rotating the coordinate frame by `π / 4` in the `(1,2)` plane produces an integrand
outside the linear span of the five unrotated Table 1 integrands on `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem rotated_table1Integrand213_notMem_span :
    let R := adjPlaneRotation (d := 3) ⟨0, by omega⟩ (Real.pi / 4)
    (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ table1Integrand213 (Rᵀ * A * R)) ∉
      Submodule.span ℝ (Set.range table1Integrands) := by
  intro R hmem
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨w, hw⟩ := hmem
  apply rotated_table1Integrand213_notMem_span_nonsingular
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨w, ?_⟩
  ext ⟨A, _⟩
  have hpt := congrFun hw A
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hpt
  exact hpt

end Independence

/-! ### 2. Discrete coordinate-permutation vs. continuous `SO(3)` symmetry (L244–L248) -/

section DiscreteVsContinuous

variable {d : ℕ}

/-- Law on `Matrix (Fin d) (Fin d) ℝ` invariant under simultaneous permutation of coordinate axes
`A ↦ P_σᵀ A P_σ` for all `σ ∈ S_d`. -/
def IsAxisPermInvariantMatrixLaw (μ : Measure (Matrix (Fin d) (Fin d) ℝ)) : Prop :=
  ∀ σ : Equiv.Perm (Fin d),
    Measure.map (fun A ↦ (Equiv.Perm.permMatrix ℝ σ)ᵀ * A * Equiv.Perm.permMatrix ℝ σ) μ = μ

theorem isAxisPermInvariantMatrixLaw_iff (μ : Measure (Matrix (Fin d) (Fin d) ℝ)) :
    IsAxisPermInvariantMatrixLaw μ ↔
      ∀ σ : Equiv.Perm (Fin d),
        Measure.map (fun A ↦ (Equiv.Perm.permMatrix ℝ σ)ᵀ * A * Equiv.Perm.permMatrix ℝ σ) μ = μ :=
  Iff.rfl

theorem IsIsotropicMatrixLaw.isAxisPermInvariantMatrixLaw
    {μ : Measure (Matrix (Fin d) (Fin d) ℝ)} (hμ : IsIsotropicMatrixLaw μ) :
    IsAxisPermInvariantMatrixLaw μ := by
  rw [isAxisPermInvariantMatrixLaw_iff]
  intro σ
  exact (isIsotropicMatrixLaw_iff μ).mp hμ (Equiv.Perm.permMatrix ℝ σ)
    (Matrix.permMatrix_mem_orthogonalGroup ℝ σ)

private lemma permMatrix_entry {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    Equiv.Perm.permMatrix ℝ σ i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma permMatrix_mul_perm {n : ℕ} (τ σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.permMatrix ℝ (τ * σ) =
      Equiv.Perm.permMatrix ℝ σ * Equiv.Perm.permMatrix ℝ τ := by
  ext i j
  rw [permMatrix_entry, Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · simp
    rfl
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

private noncomputable def permConjDiag124 (σ : Equiv.Perm (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (Equiv.Perm.permMatrix ℝ σ)ᵀ * diag3 1 2 4 * Equiv.Perm.permMatrix ℝ σ

private lemma permConjDiag124_eq_diag (σ : Equiv.Perm (Fin 3)) :
    permConjDiag124 σ = Matrix.diagonal (fun i : Fin 3 ↦ (![1, 2, 4] : Fin 3 → ℝ) (σ⁻¹ i)) := by
  ext i j
  rw [permConjDiag124, diag3, Matrix.mul_apply, Finset.sum_eq_single (σ⁻¹ i)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (σ⁻¹ i)]
    · simp only [Matrix.transpose_apply, permMatrix_entry, Matrix.diagonal_apply_eq,
        Equiv.Perm.coe_inv, σ.apply_symm_apply, ↓reduceIte, one_mul]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    · intro l _ hl
      simp only [Matrix.transpose_apply, permMatrix_entry, Equiv.Perm.coe_inv, ite_mul,
        one_mul, zero_mul, ite_eq_right_iff]
      intro h
      exact absurd (by simpa using ((Equiv.symm_apply_eq σ).mpr h.symm).symm) hl
    · simp
  · intro k _ hk
    have hzero : ((Equiv.Perm.permMatrix ℝ σ)ᵀ *
        Matrix.diagonal (![1, 2, 4] : Fin 3 → ℝ)) i k = 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_zero]
      intro l _
      by_cases hlk : l = k
      · subst hlk
        have hne : σ l ≠ i :=
          fun h ↦ hk (by simpa using ((Equiv.symm_apply_eq σ).mpr h.symm).symm)
        simp [hne]
      · simp [hlk]
    rw [hzero, zero_mul]
  · simp

private lemma permConjDiag124_det_ne_zero (σ : Equiv.Perm (Fin 3)) :
    (permConjDiag124 σ).det ≠ 0 := by
  rw [permConjDiag124_eq_diag, Matrix.det_diagonal, Fin.prod_univ_three]
  have hpos (i : Fin 3) : (0 : ℝ) < (![1, 2, 4] : Fin 3 → ℝ) (σ⁻¹ i) := by
    rcases eq_or_ne (σ⁻¹ i) 0 with h0 | h0
    · simp [h0]
    · rcases eq_or_ne (σ⁻¹ i) 1 with h1 | h1
      · simp [h1]
      · have h2 : σ⁻¹ i = 2 := by
          have hlt := (σ⁻¹ i).isLt
          ext; omega
        simp [h2]
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  positivity

private lemma table1Integrand132_permConjDiag124 (σ : Equiv.Perm (Fin 3)) :
    table1Integrand132 (permConjDiag124 σ) =
      ((![1, 2, 4] : Fin 3 → ℝ) (σ⁻¹ 1))⁻¹ * (![1, 2, 4] : Fin 3 → ℝ) (σ⁻¹ 2) := by
  have heq : permConjDiag124 σ =
      diag3 ((![1, 2, 4] : Fin 3 → ℝ) (σ⁻¹ 0))
        ((![1, 2, 4] : Fin 3 → ℝ) (σ⁻¹ 1))
        ((![1, 2, 4] : Fin 3 → ℝ) (σ⁻¹ 2)) := by
    rw [permConjDiag124_eq_diag, diag3]
    congr 1
    ext i
    fin_cases i <;> simp
  have hpos (i : Fin 3) : (0 : ℝ) < (![1, 2, 4] : Fin 3 → ℝ) (σ⁻¹ i) := by
    rcases eq_or_ne (σ⁻¹ i) 0 with h0 | h0
    · simp [h0]
    · rcases eq_or_ne (σ⁻¹ i) 1 with h1 | h1
      · simp [h1]
      · have h2 : σ⁻¹ i = 2 := by
          have hlt := (σ⁻¹ i).isLt
          ext; omega
        simp [h2]
  rw [heq, table1Integrand132_diag3 (hpos 0) (hpos 1) (hpos 2).le]

private lemma finset_sum_measure_apply {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

private lemma integrable_finset_sum_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {ι : Type*} (s : Finset ι) (x : ι → α) (f : α → ℝ) :
    Integrable f (∑ i ∈ s, Measure.dirac (x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (integrable_dirac eNorm_lt_top).add_measure ih

private lemma integral_finset_sum_dirac {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {ι : Type*} (s : Finset ι) (x : ι → α) (f : α → ℝ) :
    (∫ a, f a ∂(∑ i ∈ s, Measure.dirac (x i))) = ∑ i ∈ s, f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      integral_add_measure (integrable_dirac eNorm_lt_top)
        (integrable_finset_sum_dirac s x f),
      integral_dirac (f := f) (a := x i), ih]

private lemma sum_perm_finThree_vals :
    (∑ σ : Equiv.Perm (Fin 3),
      ((![1, 2, 4] : Fin 3 → ℝ) (σ⁻¹ 1))⁻¹ * (![1, 2, 4] : Fin 3 → ℝ) (σ⁻¹ 2)) = 37 / 4 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
       Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by
    decide
  rw [huniv]
  have hne : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 ∧
      (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 2 ∧
      (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 ∧
      (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 * Equiv.swap 1 2 ∧
      (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 1 2 * Equiv.swap 0 1 ∧
      Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 0 2 ∧
      Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 1 2 ∧
      Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 0 1 * Equiv.swap 1 2 ∧
      Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 ∧
      Equiv.swap (0 : Fin 3) 2 ≠ Equiv.swap 1 2 ∧
      Equiv.swap (0 : Fin 3) 2 ≠ Equiv.swap 0 1 * Equiv.swap 1 2 ∧
      Equiv.swap (0 : Fin 3) 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 ∧
      Equiv.swap (1 : Fin 3) 2 ≠ Equiv.swap 0 1 * Equiv.swap 1 2 ∧
      Equiv.swap (1 : Fin 3) 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 ∧
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by
    decide
  simp only [Finset.mem_insert, Finset.mem_singleton, hne, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]
  have hv1 : ((1 : Equiv.Perm (Fin 3))⁻¹ 1) = 1 ∧ ((1 : Equiv.Perm (Fin 3))⁻¹ 2) = 2 := by
    decide
  have hv2 : ((Equiv.swap (0 : Fin 3) 1)⁻¹ 1) = 0 ∧
      ((Equiv.swap (0 : Fin 3) 1)⁻¹ 2) = 2 := by decide
  have hv3 : ((Equiv.swap (0 : Fin 3) 2)⁻¹ 1) = 1 ∧
      ((Equiv.swap (0 : Fin 3) 2)⁻¹ 2) = 0 := by decide
  have hv4 : ((Equiv.swap (1 : Fin 3) 2)⁻¹ 1) = 2 ∧
      ((Equiv.swap (1 : Fin 3) 2)⁻¹ 2) = 1 := by decide
  have hv5 : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2)⁻¹ 1) = 0 ∧
      ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2)⁻¹ 2) = 1 := by decide
  have hv6 : ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1)⁻¹ 1) = 2 ∧
      ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1)⁻¹ 2) = 0 := by decide
  simp only [hv1, hv2, hv3, hv4, hv5, hv6, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  norm_num

/-- **Section 4 separation remark (L244–L248)**: coordinate-axis permutation invariance alone
does not suffice for Eq. (8) or `O(3)` isotropy. Specifically, the uniform average over the 6
axis-permutation conjugates of `diag(1, 2, 4)` is an `S_3`-axis-permutation-invariant probability
measure supported on nonsingular matrices, yet `⟨s_1 s_2^{-2} s_3⟩ = 37 / 24 ≠ 1`, so the law is
not `O(3)`-isotropic. -/
theorem exists_axisPermInvariantMatrixLaw_table1_fails :
    ∃ μ : Measure (Matrix (Fin 3) (Fin 3) ℝ),
      IsProbabilityMeasure μ ∧ IsAxisPermInvariantMatrixLaw μ ∧ (∀ᵐ A ∂μ, A.det ≠ 0) ∧
        (∫ A, table1Integrand132 A ∂μ) ≠ 1 ∧ ¬IsIsotropicMatrixLaw μ := by
  let μ : Measure (Matrix (Fin 3) (Fin 3) ℝ) :=
    ((1 : ℝ≥0∞) / 6) • ∑ σ : Equiv.Perm (Fin 3), Measure.dirac (permConjDiag124 σ)
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, finset_sum_measure_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one, smul_eq_mul, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hperm : IsAxisPermInvariantMatrixLaw μ := by
    classical
    rw [isAxisPermInvariantMatrixLaw_iff]
    intro τ
    let T : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun A ↦ (Equiv.Perm.permMatrix ℝ τ)ᵀ * A * Equiv.Perm.permMatrix ℝ τ
    have hT_meas : Measurable T :=
      ((continuous_const.mul continuous_id).mul continuous_const).measurable
    have hT_conj (σ : Equiv.Perm (Fin 3)) :
        T (permConjDiag124 σ) = permConjDiag124 (τ * σ) := by
      simp only [T, permConjDiag124, permMatrix_mul_perm, Matrix.transpose_mul, Matrix.mul_assoc]
    ext s hs
    rw [Measure.map_apply hT_meas hs]
    simp only [μ, smul_apply, finset_sum_measure_apply,
      Measure.dirac_apply' _ (hT_meas hs), Measure.dirac_apply' _ hs,
      Set.indicator_apply, Set.mem_preimage, hT_conj]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft τ)
      fun σ : Equiv.Perm (Fin 3) ↦ if permConjDiag124 σ ∈ s then (1 : ℝ≥0∞) else 0
  have hdet : ∀ᵐ A ∂μ, A.det ≠ 0 := by
    rw [ae_iff]
    have hmeas : MeasurableSet {A : Matrix (Fin 3) (Fin 3) ℝ | A.det = 0} :=
      (isClosed_eq (Continuous.matrix_det continuous_id) continuous_const).measurableSet
    have hset : {A : Matrix (Fin 3) (Fin 3) ℝ | ¬A.det ≠ 0} =
        {A : Matrix (Fin 3) (Fin 3) ℝ | A.det = 0} := by
      ext A; simp
    rw [hset]
    simp only [μ, smul_apply, finset_sum_measure_apply,
      Measure.dirac_apply' _ hmeas, Set.indicator_apply, Set.mem_ofPred_eq,
      permConjDiag124_det_ne_zero, ↓reduceIte, Finset.sum_const_zero, smul_eq_mul, mul_zero]
  have hint_val : (∫ A, table1Integrand132 A ∂μ) = 37 / 24 := by
    simp only [μ, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul, integral_finset_sum_dirac,
      table1Integrand132_permConjDiag124, sum_perm_finThree_vals]
    norm_num
  have hne_one : (∫ A, table1Integrand132 A ∂μ) ≠ 1 := by
    rw [hint_val]
    norm_num
  have hnot_iso : ¬IsIsotropicMatrixLaw μ :=
    fun hiso ↦ hne_one (table1_132_eq_one hdet hiso)
  exact ⟨μ, hprob, hperm, hdet, hne_one, hnot_iso⟩

end DiscreteVsContinuous

end Papers.arxiv_2409_04131

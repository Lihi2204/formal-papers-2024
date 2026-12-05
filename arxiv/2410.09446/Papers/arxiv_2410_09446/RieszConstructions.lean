module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyoti, Lalit Kumar Vashisht, "Operators for
   matrix-valued Riesz bases over LCA groups", arXiv:2410.09446,
   https://arxiv.org/abs/2410.09446, DOI: https://doi.org/10.1007/s00025-025-02541-z. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09446.MatrixBases
public import Papers.arxiv_2410_09446.PositiveOperators

/-!
# Operator Classes for Matrix-Valued Riesz Bases

Operator-theoretic constructions of matrix-valued Riesz bases from matrix-valued orthonormal bases
on `MatrixL2 G μ s r` ($L^2(G, \mathbb{C}^{s \times r})$) inside `Papers.arxiv_2410_09446`:

1. Gram perturbations `U† * U` and `1 + U† * U`, positive perturbations `1 + T`, `1 + T + S`, and
   `1 + T * S` (under commutativity), and finite geometric sums `∑ j ∈ Finset.range (n + 1), T ^ j`.
2. Neumann series `∑' n : ℕ, T ^ n` for strict contractions `‖T‖ < 1` without assuming positivity.
3. Matrix-valued adjointability of positive square roots `CFC.sqrt T`, Riesz-basis equivalence
   between `T` and `CFC.sqrt T`, modulus Riesz bases `CFC.sqrt (U† * U)`, and a concrete witness on
   $L^2(\mathbb{R}, \mathbb{C}^{2 \times 2})$ showing non-positive square roots of `1` need not be
   matrix-adjointable.
4. Polar-decomposition pairs `(W, P)` of matrix-valued Riesz bases, natural-power stability `U ^ n`,
   iterated dyadic square roots `iteratedSqrt n T`, and quantitative frame bounds converging to
   `(1, 1)` (asymptotic Parseval behavior) as `n → ∞`.
5. Scalar norm rescaling `(‖T‖ : ℂ) • 1` and transfer of the matrix-valued Riesz-basis property
   under trace-inner-product Loewner dominance.
6. Self-adjoint constructions via `1 + T ^ 2`, Jordan parts `1 + jordanPosPart T` and
   `1 + jordanNegPart T`, unitary decompositions of self-adjoint contractions and nonzero
   self-adjoint operators, and the four-operator Cartesian-unitary family associated with a general
   matrix-adjointable bounded operator.

## Main declarations

* `IsMatrixOrthonormalBasis.isMatrixRieszBasis_adjoint_mul_self`,
  `IsMatrixOrthonormalBasis.isMatrixRieszBasis_one_add_adjoint_mul_self`,
  `exists_sum_isMatrixRieszBasis_not_isMatrixRieszBasis`,
  `isMatrixRieszBasis_one_add_of_isPositive`, `isMatrixRieszBasis_one_add_add_of_isPositive`,
  `isMatrixRieszBasis_one_add_mul_of_commute`, `isMatrixRieszBasis_positive_perturbations`,
  `IsMatrixAdjointable.sum`, `isMatrixRieszBasis_geom_sum_of_isPositive`
* `not_summable_pow_one_matrixL2`, `summable_pow_of_norm_lt_one`,
  `hasSum_pow_eq_inv_one_sub`, `bijective_tsum_pow_of_norm_lt_one`,
  `isMatrixAdjointable_tsum_pow_of_norm_lt_one`, `isMatrixRieszBasis_tsum_pow_of_norm_lt_one`
* `exists_isPositive_adjoint_and_sq_eq_one_not_isMatrixAdjointable`,
  `isMatrixAdjointable_cfcSqrt`, `isMatrixRieszBasis_iff_cfcSqrt`,
  `isMatrixRieszBasis_cfcSqrt_of_bijective`,
  `IsMatrixOrthonormalBasis.isMatrixRieszBasis_cfcSqrt_iff`,
  `isMatrixRieszBasis_cfcSqrt_adjoint_mul_self`
* `exists_mul_isMatrixRieszBasis_factors_not_isMatrixRieszBasis`,
  `exists_polar_isMatrixRieszBasis_pair`, `isMatrixRieszBasis_pow`,
  `isMatrixAdjointable_iteratedSqrt`, `isMatrixRieszBasis_iteratedSqrt`,
  `isMatrixFrameWith_iteratedSqrt`, `tendsto_iteratedSqrt_lowerFrameBound`,
  `tendsto_iteratedSqrt_upperFrameBound`, `isMatrixFrameWith_iteratedSqrt_and_tendsto`
* `isMatrixRieszBasis_norm_smul_one`, `isMatrixRieszBasis_norm_smul_one_of_isMatrixRieszBasis`,
  `re_trace_matrixInner_le_norm_smul_one`, `isMatrixRieszBasis_of_re_trace_matrixInner_le`
* `isMatrixRieszBasis_one_add_sq`, `isMatrixAdjointable_jordanPosPart`,
  `isMatrixAdjointable_jordanNegPart`, `isMatrixRieszBasis_jordan_pair`,
  `isMatrixRieszBasis_one_add_jordanPosPart`, `isMatrixRieszBasis_one_add_jordanNegPart`,
  `isMatrixRieszBasis_add_I_smul_cfcSqrt_one_sub_sq`,
  `isMatrixRieszBasis_sub_I_smul_cfcSqrt_one_sub_sq`,
  `isMatrixRieszBasis_add_and_sub_I_smul_cfcSqrt_one_sub_sq`,
  `isMatrixRieszBasis_inv_norm_smul_add_I_smul_cfcSqrt`,
  `isMatrixRieszBasis_inv_norm_smul_sub_I_smul_cfcSqrt`,
  `isMatrixRieszBasis_inv_norm_smul_add_and_sub_I_smul_cfcSqrt`,
  `isMatrixRieszBasis_omega1`, `isMatrixRieszBasis_omega2`, `isMatrixRieszBasis_omega3`,
  `isMatrixRieszBasis_omega4`, `isMatrixRieszBasis_omega_four`

## Source correspondence

* Section 3 (`main.tex`, lines 224–301 and 373–460):
  * `\label{thpi}` and observations (lines 225–234):
    `IsMatrixOrthonormalBasis.isMatrixRieszBasis_adjoint_mul_self`,
    `exists_sum_isMatrixRieszBasis_not_isMatrixRieszBasis`,
    `IsMatrixOrthonormalBasis.isMatrixRieszBasis_one_add_adjoint_mul_self`,
    `isMatrixRieszBasis_one_add_of_isPositive`, `isMatrixRieszBasis_one_add_add_of_isPositive`,
    `isMatrixRieszBasis_one_add_mul_of_commute`, `isMatrixRieszBasis_positive_perturbations`.
  * `\label{cose}` (lines 235–237): `IsMatrixAdjointable.sum`,
    `isMatrixRieszBasis_geom_sum_of_isPositive`.
  * `\label{thm3.3I}` and remark (lines 238–244): `not_summable_pow_one_matrixL2`,
    `summable_pow_of_norm_lt_one`, `hasSum_pow_eq_inv_one_sub`, `bijective_tsum_pow_of_norm_lt_one`,
    `isMatrixAdjointable_tsum_pow_of_norm_lt_one`, `isMatrixRieszBasis_tsum_pow_of_norm_lt_one`.
  * `\label{prosq}`, and remark (lines 245–300):
    `exists_isPositive_adjoint_and_sq_eq_one_not_isMatrixAdjointable`,
    `isMatrixAdjointable_cfcSqrt`, `isMatrixRieszBasis_cfcSqrt_of_bijective`,
    `isMatrixRieszBasis_iff_cfcSqrt`, `IsMatrixOrthonormalBasis.isMatrixRieszBasis_cfcSqrt_iff`,
    `isMatrixRieszBasis_cfcSqrt_adjoint_mul_self`.
  * `\label{thmpol}`, and Parseval remark (lines 373–400):
    `exists_mul_isMatrixRieszBasis_factors_not_isMatrixRieszBasis`, `isMatrixRieszBasis_pow`,
    `exists_polar_isMatrixRieszBasis_pair`, `isMatrixAdjointable_iteratedSqrt`,
    `isMatrixRieszBasis_iteratedSqrt`, `isMatrixFrameWith_iteratedSqrt`,
    `tendsto_iteratedSqrt_lowerFrameBound`, `tendsto_iteratedSqrt_upperFrameBound`,
    `isMatrixFrameWith_iteratedSqrt_and_tendsto`.
  * Norm scaling and Loewner comparison following `\label{2ps}` (lines 402–417):
    `isMatrixRieszBasis_norm_smul_one`,
    `isMatrixRieszBasis_norm_smul_one_of_isMatrixRieszBasis`,
    `re_trace_matrixInner_le_norm_smul_one`,
    `isMatrixRieszBasis_of_re_trace_matrixInner_le`.
  * `\label{thmmisc24}`, and `\label{clarefii}` (lines 418–459):
    `isMatrixRieszBasis_one_add_sq`, `isMatrixAdjointable_jordanPosPart`,
    `isMatrixAdjointable_jordanNegPart`, `isMatrixRieszBasis_one_add_jordanPosPart`,
    `isMatrixRieszBasis_one_add_jordanNegPart`, `isMatrixRieszBasis_jordan_pair`,
    `isMatrixRieszBasis_add_I_smul_cfcSqrt_one_sub_sq`,
    `isMatrixRieszBasis_sub_I_smul_cfcSqrt_one_sub_sq`,
    `isMatrixRieszBasis_add_and_sub_I_smul_cfcSqrt_one_sub_sq`,
    `isMatrixRieszBasis_inv_norm_smul_add_I_smul_cfcSqrt`,
    `isMatrixRieszBasis_inv_norm_smul_sub_I_smul_cfcSqrt`,
    `isMatrixRieszBasis_inv_norm_smul_add_and_sub_I_smul_cfcSqrt`, `isMatrixRieszBasis_omega1`,
    `isMatrixRieszBasis_omega2`, `isMatrixRieszBasis_omega3`, `isMatrixRieszBasis_omega4`,
    `isMatrixRieszBasis_omega_four`.

## Formalization Notes

* Statement discrepancies in `\label{thsa2}` and `\label{clarefii}` (`main.tex`, lines 439–459):
  the unitary normalization formulas require `T ≠ 0` in `\label{thsa2}`, `T + T† ≠ 0` for
  `\Omega_1, \Omega_2`, and `T - T† ≠ 0` for `\Omega_3, \Omega_4` (when `T = 0`, `T + T† = 0` as
  for skew-adjoint `i • 1`, or `T - T† = 0` as for self-adjoint `1`, both the norm in the
  denominator and the unnormalized operator numerator vanish identically, so no scalar
  normalization can yield a matrix-valued Riesz basis). These nonvanishing hypotheses are stated
  explicitly below.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2410_09446

open Filter Set Topology ContinuousLinearMap MeasureTheory
open scoped ENNReal NNReal InnerProduct InnerProductSpace ComplexConjugate
open scoped Matrix Matrix.Norms.Frobenius Papers.arxiv_2410_09446

/-- Canonical `ℝ`-normed-space structure on bounded `ℂ`-linear operators on `MatrixL2 G μ s r` via
scalar restriction along `ℝ → ℂ`, matching the continuous functional calculus on `H →L[ℂ] H`. -/
@[instance_reducible]
scoped instance (priority := 2000) instNormedSpaceRealMatrixL2CLM
    {G : Type*} [MeasurableSpace G] {μ : Measure G} {s r : ℕ} :
    NormedSpace ℝ (MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) :=
  NormedSpace.complexToReal

/-- Canonical `ℝ`-module structure on bounded `ℂ`-linear operators on `MatrixL2 G μ s r` via scalar
restriction along `ℝ → ℂ`, aligning `CFC.sqrt` with general Hilbert-space functional calculus. -/
@[instance_reducible]
scoped instance (priority := 2000) instModuleRealMatrixL2CLM
    {G : Type*} [MeasurableSpace G] {μ : Measure G} {s r : ℕ} :
    Module ℝ (MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) :=
  NormedSpace.complexToReal.toModule

/-! ### 1. Separation Witnesses on $L^2(\mathbb{R}, \mathbb{C}^{2 \times 2})$ -/

section ConcreteWitnesses

/-- On `MatrixL2 ℝ volume 2 2`, the pointwise sum of two matrix-valued Riesz bases need not be a
matrix-valued Riesz basis (`realDiagMatrixOrthonormalBasis` and its negation sum to `0`). -/
theorem exists_sum_isMatrixRieszBasis_not_isMatrixRieszBasis :
    ∃ F₁ F₂ : ℕ → MatrixL2 ℝ volume 2 2,
      IsMatrixRieszBasis F₁ ∧ IsMatrixRieszBasis F₂ ∧
        ¬ IsMatrixRieszBasis (fun k ↦ F₁ k + F₂ k) := by
  let E := realDiagMatrixOrthonormalBasis
  have hE : IsMatrixOrthonormalBasis E := isMatrixOrthonormalBasis_realDiagMatrixOrthonormalBasis
  have hneg_bij : Function.Bijective (-(1 : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2)) :=
    Function.Involutive.bijective fun _ ↦ by simp
  refine ⟨E, fun k ↦ (-(1 : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2)) (E k),
    hE.isMatrixRieszBasis, hE.isMatrixRieszBasis_map hneg_bij isMatrixAdjointable_one.neg, ?_⟩
  have hzero : (fun k ↦ E k + (-(1 : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2)) (E k)) =
      fun k ↦ (0 : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2) (E k) :=
    funext fun _ ↦ by simp
  rw [hzero, isMatrixRieszBasis_map_iff_bijective hE isMatrixAdjointable_zero]
  intro hbij
  have h01 : E 0 = 0 := hbij.1 (by simp)
  have htr := congrArg Matrix.trace (h01 ▸ hE.1 0)
  simp at htr

/-- On `MatrixL2 ℝ volume 2 2`, the geometric series `n ↦ (1 : _) ^ n` of the positive
matrix-adjointable identity operator `1` fails to converge (`‖T‖ < 1` is sharp). -/
theorem not_summable_pow_one_matrixL2 :
    ¬ Summable (fun n : ℕ ↦ (1 : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2) ^ n) := by
  simp only [one_pow]
  have hne : (1 : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2) ≠ 0 := fun h0 ↦ by
    have hE := isMatrixOrthonormalBasis_realDiagMatrixOrthonormalBasis
    have hE0 : realDiagMatrixOrthonormalBasis 0 = 0 := by
      simpa using congrArg (fun T ↦ T (realDiagMatrixOrthonormalBasis 0)) h0
    have htr := congrArg Matrix.trace (hE0 ▸ hE.1 0)
    simp at htr
  exact fun hs ↦ hne (tendsto_nhds_unique hs.tendsto_atTop_zero tendsto_const_nhds).symm

/-- On `MatrixL2 ℝ volume 2 2`, `1` is positive and matrix-adjointable, yet admits a bijective
Hilbert-self-adjoint square root (`firstRowSwapOp`) that is not matrix-adjointable. -/
theorem exists_isPositive_adjoint_and_sq_eq_one_not_isMatrixAdjointable :
    (1 : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2).IsPositive ∧
      IsMatrixAdjointable (1 : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2) ∧
      ∃ U : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2,
        Function.Bijective U ∧ U† = U ∧ U * U = 1 ∧ ¬ IsMatrixAdjointable U :=
  ⟨ContinuousLinearMap.isPositive_one, isMatrixAdjointable_one, firstRowSwapOp,
    bijective_firstRowSwapOp, adjoint_firstRowSwapOp, firstRowSwapOp_mul_self,
    not_isMatrixAdjointable_firstRowSwapOp⟩

/-- On `MatrixL2 ℝ volume 2 2`, an arbitrary factorization `U = U₁ * U₂` of a Riesz-basis generator
`U` need not yield Riesz-basis generators `U₁, U₂` (`1 = firstRowSwapOp * firstRowSwapOp`). -/
theorem exists_mul_isMatrixRieszBasis_factors_not_isMatrixRieszBasis :
    ∃ (E : ℕ → MatrixL2 ℝ volume 2 2)
      (U U₁ U₂ : MatrixL2 ℝ volume 2 2 →L[ℂ] MatrixL2 ℝ volume 2 2),
      IsMatrixOrthonormalBasis E ∧ IsMatrixRieszBasis (fun k ↦ U (E k)) ∧ U = U₁ * U₂ ∧
        ¬ IsMatrixRieszBasis (fun k ↦ U₁ (E k)) ∧ ¬ IsMatrixRieszBasis (fun k ↦ U₂ (E k)) := by
  let b := (nonempty_hilbertBasis_nat_lp (volume : Measure ℝ)).some
  exact ⟨realDiagMatrixOrthonormalBasis, 1, firstRowSwapOp, firstRowSwapOp,
    isMatrixOrthonormalBasis_realDiagMatrixOrthonormalBasis,
    isMatrixOrthonormalBasis_realDiagMatrixOrthonormalBasis.isMatrixRieszBasis_map
      Function.bijective_id isMatrixAdjointable_one,
    firstRowSwapOp_mul_self.symm, not_isMatrixRieszBasis_firstRowSwapOp_diag b,
    not_isMatrixRieszBasis_firstRowSwapOp_diag b⟩

end ConcreteWitnesses

/-! ### 2. Positive Perturbations, Finite Geometric Sums, and Neumann Series -/

section Constructions

variable {G : Type*} [MeasurableSpace G] {μ : Measure G} {s r : ℕ}

/-- If `E` is a matrix-valued orthonormal basis and `U` is a bijective matrix-adjointable bounded
operator, then `k ↦ (U† * U) (E k)` is a matrix-valued Riesz basis. -/
theorem IsMatrixOrthonormalBasis.isMatrixRieszBasis_adjoint_mul_self {ι : Type*}
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E)
    {U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} (hU_bij : Function.Bijective U)
    (hU_adj : IsMatrixAdjointable U) : IsMatrixRieszBasis (fun k ↦ (U† * U) (E k)) :=
  hE.isMatrixRieszBasis_map (bijective_adjoint_mul_self hU_bij)
    ((IsMatrixAdjointable.adjoint.mpr hU_adj).mul hU_adj)

/-- If `E` is a matrix-valued orthonormal basis and `U` is any matrix-adjointable bounded operator,
then `k ↦ (1 + U† * U) (E k)` is a matrix-valued Riesz basis. -/
theorem IsMatrixOrthonormalBasis.isMatrixRieszBasis_one_add_adjoint_mul_self {ι : Type*}
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E)
    {U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} (hU_adj : IsMatrixAdjointable U) :
    IsMatrixRieszBasis (fun k ↦ (1 + U† * U) (E k)) :=
  hE.isMatrixRieszBasis_map
    (bijective_one_add_of_isPositive
      (isPositive_adjoint_mul_self U))
    (isMatrixAdjointable_one.add ((IsMatrixAdjointable.adjoint.mpr hU_adj).mul hU_adj))

/-- For any positive matrix-adjointable operator `T` and matrix-valued orthonormal basis `E`,
`k ↦ (1 + T) (E k)` is a matrix-valued Riesz basis. -/
theorem isMatrixRieszBasis_one_add_of_isPositive {ι : Type*}
    {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} (hT_pos : T.IsPositive)
    (hT_adj : IsMatrixAdjointable T) {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) :
    IsMatrixRieszBasis (fun k ↦ (1 + T) (E k)) :=
  hE.isMatrixRieszBasis_map (bijective_one_add_of_isPositive hT_pos)
    (isMatrixAdjointable_one.add hT_adj)

/-- For any positive matrix-adjointable bounded operators `T` and `S` and matrix-valued orthonormal
basis `E`, `k ↦ (1 + T + S) (E k)` is a matrix-valued Riesz basis. -/
theorem isMatrixRieszBasis_one_add_add_of_isPositive {ι : Type*}
    {T S : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} (hT_pos : T.IsPositive) (hS_pos : S.IsPositive)
    (hT_adj : IsMatrixAdjointable T) (hS_adj : IsMatrixAdjointable S)
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) :
    IsMatrixRieszBasis (fun k ↦ (1 + T + S) (E k)) := by
  rw [add_assoc]
  exact isMatrixRieszBasis_one_add_of_isPositive (hT_pos.add hS_pos) (hT_adj.add hS_adj) hE

/-- For commuting positive matrix-adjointable bounded operators `T` and `S` and matrix-valued
orthonormal basis `E`, `k ↦ (1 + T * S) (E k)` is a matrix-valued Riesz basis. -/
theorem isMatrixRieszBasis_one_add_mul_of_commute {ι : Type*}
    {T S : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} (hT_pos : T.IsPositive) (hS_pos : S.IsPositive)
    (hT_adj : IsMatrixAdjointable T) (hS_adj : IsMatrixAdjointable S)
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) (hcomm : T * S = S * T) :
    IsMatrixRieszBasis (fun k ↦ (1 + T * S) (E k)) :=
  isMatrixRieszBasis_one_add_of_isPositive
    (isPositive_mul_of_commute hT_pos hS_pos hcomm) (hT_adj.mul hS_adj) hE

/-- Combined positive-perturbation Riesz-basis theorem for `(1 + T) E`, `(1 + S) E`,
`(1 + T + S) E`, and (under `T * S = S * T`) `(1 + T * S) E`. -/
theorem isMatrixRieszBasis_positive_perturbations {ι : Type*}
    {T S : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} (hT_pos : T.IsPositive) (hS_pos : S.IsPositive)
    (hT_adj : IsMatrixAdjointable T) (hS_adj : IsMatrixAdjointable S)
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) :
    (IsMatrixRieszBasis (fun k ↦ (1 + T) (E k)) ∧ IsMatrixRieszBasis (fun k ↦ (1 + S) (E k))) ∧
      IsMatrixRieszBasis (fun k ↦ (1 + T + S) (E k)) ∧
      (T * S = S * T → IsMatrixRieszBasis (fun k ↦ (1 + T * S) (E k))) :=
  ⟨⟨isMatrixRieszBasis_one_add_of_isPositive hT_pos hT_adj hE,
    isMatrixRieszBasis_one_add_of_isPositive hS_pos hS_adj hE⟩,
    isMatrixRieszBasis_one_add_add_of_isPositive hT_pos hS_pos hT_adj hS_adj hE,
    isMatrixRieszBasis_one_add_mul_of_commute hT_pos hS_pos hT_adj hS_adj hE⟩

/-- Matrix-adjointable bounded operators on `MatrixL2 G μ s r` are closed under finite sums. -/
theorem IsMatrixAdjointable.sum {α : Type*} (S : Finset α)
    {F : α → MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hF : ∀ a ∈ S, IsMatrixAdjointable (F a)) : IsMatrixAdjointable (∑ a ∈ S, F a) := by
  classical
  induction S using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using isMatrixAdjointable_zero
  | @insert a B ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a B)).add
      (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))

/-- For any positive matrix-adjointable operator `T`, matrix-valued orthonormal basis `E`, and
`n : ℕ`, `k ↦ (∑ j ∈ Finset.range (n + 1), T ^ j) (E k)` is a matrix-valued Riesz basis. -/
theorem isMatrixRieszBasis_geom_sum_of_isPositive {ι : Type*}
    {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} (hT_pos : T.IsPositive)
    (hT_adj : IsMatrixAdjointable T) {E : ι → MatrixL2 G μ s r}
    (hE : IsMatrixOrthonormalBasis E) (n : ℕ) :
    IsMatrixRieszBasis (fun k ↦ (∑ j ∈ Finset.range (n + 1), T ^ j) (E k)) :=
  hE.isMatrixRieszBasis_map (bijective_geom_sum_of_isPositive hT_pos n)
    (IsMatrixAdjointable.sum _ fun j _ ↦ hT_adj.pow j)

/-- For `‖T‖ < 1`, the power series `fun n : ℕ ↦ T ^ n` is summable in operator norm. -/
theorem summable_pow_of_norm_lt_one {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT_norm : ‖T‖ < 1) : Summable (fun n : ℕ ↦ T ^ n) :=
  summable_geometric_of_norm_lt_one hT_norm

/-- For `‖T‖ < 1`, `fun n : ℕ ↦ T ^ n` sums to `Ring.inverse (1 - T)` (where `1 - T` is a unit). -/
theorem hasSum_pow_eq_inv_one_sub {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT_norm : ‖T‖ < 1) : HasSum (fun n : ℕ ↦ T ^ n) (Ring.inverse (1 - T)) :=
  hasSum_geom_series_inverse T hT_norm

/-- If `T` is matrix-adjointable and `‖T‖ < 1`, then `∑' n : ℕ, T ^ n` is matrix-adjointable. -/
theorem isMatrixAdjointable_tsum_pow_of_norm_lt_one {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT_adj : IsMatrixAdjointable T) (hT_norm : ‖T‖ < 1) :
    IsMatrixAdjointable (∑' n : ℕ, T ^ n) := by
  have hUnit : IsUnit (1 - T) := isUnit_one_sub_of_norm_lt_one hT_norm
  have heq : (∑' n : ℕ, T ^ n) = (↑hUnit.unit⁻¹ : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) :=
    hUnit.mul_left_cancel ((mul_neg_geom_series T hT_norm).trans hUnit.mul_val_inv.symm)
  rw [heq]
  exact IsMatrixAdjointable.unit_inv hUnit (isMatrixAdjointable_one.sub hT_adj)

/-- For `‖T‖ < 1`, the Neumann series operator `∑' n : ℕ, T ^ n` is bijective. -/
theorem bijective_tsum_pow_of_norm_lt_one {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT_norm : ‖T‖ < 1) :
    Function.Bijective (∑' n : ℕ, T ^ n : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) :=
  ContinuousLinearMap.isUnit_iff_bijective.mp ⟨(Units.oneSub T hT_norm)⁻¹, rfl⟩

/-- If `T` is matrix-adjointable with `‖T‖ < 1` and `E` is a matrix-valued orthonormal basis, then
`k ↦ (∑' n : ℕ, T ^ n) (E k)` is a matrix-valued Riesz basis. -/
theorem isMatrixRieszBasis_tsum_pow_of_norm_lt_one {ι : Type*}
    {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} (hT_adj : IsMatrixAdjointable T)
    (hT_norm : ‖T‖ < 1) {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) :
    IsMatrixRieszBasis (fun k ↦ (∑' n : ℕ, T ^ n) (E k)) :=
  hE.isMatrixRieszBasis_map (bijective_tsum_pow_of_norm_lt_one hT_norm)
    (isMatrixAdjointable_tsum_pow_of_norm_lt_one hT_adj hT_norm)

/-! ### 3. Positive Square Roots, Polar Decomposition, and Iterated Square Roots -/

/-- If a positive bounded operator `T` on `MatrixL2 G μ s r` is matrix-adjointable, then its unique
positive square root `CFC.sqrt T` is also matrix-adjointable. -/
theorem isMatrixAdjointable_cfcSqrt {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT_pos : T.IsPositive) (hT_adj : IsMatrixAdjointable T) :
    IsMatrixAdjointable (CFC.sqrt T) := by
  obtain ⟨p, hp⟩ := exists_polynomial_tendsto_cfcSqrt hT_pos
  have hp_adj : Tendsto (fun k ↦ (Polynomial.aeval T (p k))†) atTop (𝓝 ((CFC.sqrt T)†)) :=
    (ContinuousLinearMap.adjoint.continuous.tendsto _).comp hp
  exact isMatrixAdjointable_of_tendsto_apply (fun k ↦ hT_adj.aeval (p k))
    (fun x ↦ ((ContinuousLinearMap.apply ℂ _ x).continuous.tendsto _).comp hp)
    (fun y ↦ ((ContinuousLinearMap.apply ℂ _ y).continuous.tendsto _).comp hp_adj)

/-- If `T` is a bijective positive matrix-adjointable bounded operator and `E` is a matrix-valued
orthonormal basis, then `k ↦ CFC.sqrt T (E k)` is a matrix-valued Riesz basis. -/
theorem isMatrixRieszBasis_cfcSqrt_of_bijective {ι : Type*}
    {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} (hT_bij : Function.Bijective T)
    (hT_pos : T.IsPositive) (hT_adj : IsMatrixAdjointable T)
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) :
    IsMatrixRieszBasis (fun k ↦ CFC.sqrt T (E k)) :=
  hE.isMatrixRieszBasis_map (bijective_cfcSqrt_of_bijective hT_pos hT_bij)
    (isMatrixAdjointable_cfcSqrt hT_pos hT_adj)

/-- For any bijective positive matrix-adjointable operator `T` and any family `E`,
`k ↦ T (E k)` is a matrix-valued Riesz basis iff `k ↦ CFC.sqrt T (E k)` is. -/
theorem isMatrixRieszBasis_iff_cfcSqrt {ι : Type*}
    {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} (hT_bij : Function.Bijective T)
    (hT_pos : T.IsPositive) (hT_adj : IsMatrixAdjointable T) {E : ι → MatrixL2 G μ s r} :
    IsMatrixRieszBasis (fun k ↦ T (E k)) ↔ IsMatrixRieszBasis (fun k ↦ CFC.sqrt T (E k)) := by
  have hsqrt_bij : Function.Bijective (CFC.sqrt T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) :=
    bijective_cfcSqrt_of_bijective hT_pos hT_bij
  have hsqrt_adj : IsMatrixAdjointable (CFC.sqrt T) := isMatrixAdjointable_cfcSqrt hT_pos hT_adj
  let eT : MatrixL2 G μ s r ≃L[ℂ] MatrixL2 G μ s r :=
    ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hT_bij.1)
      (LinearMap.range_eq_top.mpr hT_bij.2)
  have heT_symm_adj : IsMatrixAdjointable (eT.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) :=
    IsMatrixAdjointable.symm eT hT_adj
  constructor
  · rintro ⟨U, E₀, hE₀, hU_bij, hU_adj, hEq⟩
    refine ⟨CFC.sqrt T ∘L (eT.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) ∘L U, E₀, hE₀,
      hsqrt_bij.comp (eT.symm.bijective.comp hU_bij),
      hsqrt_adj.comp (heT_symm_adj.comp hU_adj), fun k ↦ ?_⟩
    dsimp only
    have hEk : E k = eT.symm (U (E₀ k)) :=
      (eT.symm_apply_apply (E k)).symm.trans (congrArg eT.symm (hEq k))
    rw [hEk, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    rfl
  · rintro ⟨U, E₀, hE₀, hU_bij, hU_adj, hEq⟩
    refine ⟨CFC.sqrt T ∘L U, E₀, hE₀, hsqrt_bij.comp hU_bij, hsqrt_adj.comp hU_adj, fun k ↦ ?_⟩
    dsimp only
    have hEqk : CFC.sqrt T (E k) = U (E₀ k) := hEq k
    calc
      T (E k) = (CFC.sqrt T ∘L CFC.sqrt T) (E k) := by
        rw [cfcSqrt_comp_self hT_pos]
      _ = CFC.sqrt T (CFC.sqrt T (E k)) := rfl
      _ = (CFC.sqrt T ∘L U) (E₀ k) := by rw [hEqk, ContinuousLinearMap.comp_apply]

/-- For a matrix-valued orthonormal basis `E` and any positive matrix-adjointable operator `T` (not
assumed bijective a priori), `k ↦ T (E k)` is a matrix-valued Riesz basis iff
`k ↦ CFC.sqrt T (E k)` is. -/
theorem IsMatrixOrthonormalBasis.isMatrixRieszBasis_cfcSqrt_iff {ι : Type*}
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E)
    {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT_pos : T.IsPositive) (hT_adj : IsMatrixAdjointable T) :
    IsMatrixRieszBasis (fun k ↦ T (E k)) ↔ IsMatrixRieszBasis (fun k ↦ CFC.sqrt T (E k)) := by
  rw [isMatrixRieszBasis_map_iff_bijective hE hT_adj,
    isMatrixRieszBasis_map_iff_bijective hE (isMatrixAdjointable_cfcSqrt hT_pos hT_adj),
    bijective_cfcSqrt_iff hT_pos]

/-- If `E` is a matrix-valued orthonormal basis and `U` is a bijective matrix-adjointable bounded
operator, then `k ↦ CFC.sqrt (U† * U) (E k)` is a matrix-valued Riesz basis. -/
theorem isMatrixRieszBasis_cfcSqrt_adjoint_mul_self {ι : Type*}
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E)
    {U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hU_bij : Function.Bijective U) (hU_adj : IsMatrixAdjointable U) :
    IsMatrixRieszBasis (fun k ↦ CFC.sqrt (U† * U) (E k)) :=
  isMatrixRieszBasis_cfcSqrt_of_bijective
    (bijective_adjoint_mul_self hU_bij)
    (isPositive_adjoint_mul_self U)
    ((IsMatrixAdjointable.adjoint.mpr hU_adj).mul hU_adj) hE

/-- Polar decomposition of matrix-valued Riesz bases: if `E` is a matrix-valued orthonormal basis
and `U` is a bijective matrix-adjointable bounded operator, there exist a unitary matrix-adjointable
bijection `W` and a positive matrix-adjointable bijection `P` such that `U = W ∘L P` and both
`k ↦ W (E k)` and `k ↦ P (E k)` are matrix-valued Riesz bases. -/
theorem exists_polar_isMatrixRieszBasis_pair {ι : Type*}
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E)
    {U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hU_bij : Function.Bijective U) (hU_adj : IsMatrixAdjointable U) :
    ∃ W P : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r,
      IsMatrixAdjointable W ∧ Function.Bijective W ∧
        W ∈ unitary (MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) ∧
        IsMatrixAdjointable P ∧ P.IsPositive ∧ Function.Bijective P ∧ U = W ∘L P ∧
        IsMatrixRieszBasis (fun k ↦ W (E k)) ∧ IsMatrixRieszBasis (fun k ↦ P (E k)) := by
  set P : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r := CFC.sqrt (U† * U)
  have hP_pos : P.IsPositive :=
    isPositive_cfcSqrt (isPositive_adjoint_mul_self U)
  have hP_bij : Function.Bijective P :=
    bijective_cfcSqrt_adjoint_mul_self hU_bij
  have hP_adj : IsMatrixAdjointable P :=
    isMatrixAdjointable_cfcSqrt (isPositive_adjoint_mul_self U)
      ((IsMatrixAdjointable.adjoint.mpr hU_adj).mul hU_adj)
  set eP : MatrixL2 G μ s r ≃L[ℂ] MatrixL2 G μ s r :=
    ContinuousLinearEquiv.ofBijective P (LinearMap.ker_eq_bot.mpr hP_bij.1)
      (LinearMap.range_eq_top.mpr hP_bij.2)
  set W : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r :=
    U ∘L (eP.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)
  have hW_adj : IsMatrixAdjointable W := hU_adj.comp (IsMatrixAdjointable.symm eP hP_adj)
  have hW_unit : W ∈ unitary (MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) := by
    simpa only [W, eP, P] using comp_symm_ofBijective_cfcSqrt_mem_unitary hU_bij
  have hW_bij : Function.Bijective W := by
    simpa only [W, eP, P] using bijective_comp_symm_ofBijective_cfcSqrt hU_bij
  have hU_eq : U = W ∘L P := by
    simpa only [W, eP, P] using eq_comp_symm_ofBijective_comp_cfcSqrt hU_bij
  exact ⟨W, P, hW_adj, hW_bij, hW_unit, hP_adj, hP_pos, hP_bij, hU_eq,
    hE.isMatrixRieszBasis_map hW_bij hW_adj, hE.isMatrixRieszBasis_map hP_bij hP_adj⟩

/-- If `E` is a matrix-valued orthonormal basis and `U` is a bijective matrix-adjointable bounded
operator, then `k ↦ (U ^ n) (E k)` is a matrix-valued Riesz basis for every `n : ℕ`. -/
theorem isMatrixRieszBasis_pow {ι : Type*} {E : ι → MatrixL2 G μ s r}
    (hE : IsMatrixOrthonormalBasis E) {U : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hU_bij : Function.Bijective U) (hU_adj : IsMatrixAdjointable U) (n : ℕ) :
    IsMatrixRieszBasis (fun k ↦ (U ^ n) (E k)) :=
  hE.isMatrixRieszBasis_map
    (ContinuousLinearMap.isUnit_iff_bijective.mp
      ((ContinuousLinearMap.isUnit_iff_bijective.mpr hU_bij).pow n)) (hU_adj.pow n)

/-- Every iterated square root `iteratedSqrt n T` of a positive
matrix-adjointable operator `T` on `MatrixL2 G μ s r` is matrix-adjointable. -/
theorem isMatrixAdjointable_iteratedSqrt {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT_pos : T.IsPositive) (hT_adj : IsMatrixAdjointable T) (n : ℕ) :
    IsMatrixAdjointable (iteratedSqrt n T) := by
  induction n with
  | zero => simpa only [iteratedSqrt_zero] using hT_adj
  | succ k ih =>
    rw [iteratedSqrt_succ]
    exact isMatrixAdjointable_cfcSqrt (isPositive_iteratedSqrt hT_pos k) ih

/-- If `E` is a matrix-valued orthonormal basis and `T` is a bijective positive matrix-adjointable
bounded operator, then `k ↦ iteratedSqrt n T (E k)` is a matrix-valued Riesz
basis for every `n : ℕ`. -/
theorem isMatrixRieszBasis_iteratedSqrt {ι : Type*} {E : ι → MatrixL2 G μ s r}
    (hE : IsMatrixOrthonormalBasis E) {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT_bij : Function.Bijective T) (hT_adj : IsMatrixAdjointable T) (hT_pos : T.IsPositive)
    (n : ℕ) : IsMatrixRieszBasis (fun k ↦ iteratedSqrt n T (E k)) :=
  hE.isMatrixRieszBasis_map ((bijective_iteratedSqrt_iff hT_pos n).mpr hT_bij)
    (isMatrixAdjointable_iteratedSqrt hT_pos hT_adj n)

private lemma tendsto_const_rpow_two_mul_half_pow {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ c ^ (2 * (1 / 2 : ℝ) ^ n)) atTop (𝓝 1) := by
  have hexp : Tendsto (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
  simpa only [Function.comp_def, Real.rpow_zero] using
    ((Real.continuous_const_rpow hc.ne').tendsto 0).comp hexp

private lemma norm_pos_and_symm_norm_pos_of_orthonormal [NeZero s] {ι : Type*} [Nonempty ι]
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E)
    {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} (hT_bij : Function.Bijective T) :
    let eT : MatrixL2 G μ s r ≃L[ℂ] MatrixL2 G μ s r :=
      ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hT_bij.1)
        (LinearMap.range_eq_top.mpr hT_bij.2)
    0 < ‖T‖ ∧ 0 < ‖(eT.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)‖ := by
  intro eT
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  have hEk₀_ne : E k₀ ≠ 0 := fun h0 ↦ by
    have htr := congrArg Matrix.trace (h0 ▸ hE.1 k₀)
    simp only [matrixInner_zero_left, Matrix.trace_zero, Matrix.trace_one, Fintype.card_fin] at htr
    exact (Nat.cast_ne_zero.mpr (NeZero.ne s)) htr.symm
  refine ⟨norm_pos_iff.mpr fun hT0 ↦ hEk₀_ne (hT_bij.1 (by simp [hT0])),
    norm_pos_iff.mpr fun h0 ↦ hEk₀_ne ?_⟩
  have heq := congrArg (fun S : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r ↦ S (T (E k₀))) h0
  simpa only [ContinuousLinearEquiv.coe_coe, zero_apply] using
    (eT.symm_apply_apply (E k₀)).symm.trans heq

/-- Quantitative frame bounds `‖eT.symm‖⁻¹ ^ (2 * (1 / 2) ^ n)` and `‖T‖ ^ (2 * (1 / 2) ^ n)` for
`k ↦ iteratedSqrt n T (E k)`. -/
theorem isMatrixFrameWith_iteratedSqrt [NeZero s] {ι : Type*} [Nonempty ι]
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E)
    {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} (hT_bij : Function.Bijective T)
    (hT_adj : IsMatrixAdjointable T) (hT_pos : T.IsPositive) (n : ℕ) :
    let eT := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hT_bij.1)
      (LinearMap.range_eq_top.mpr hT_bij.2)
    IsMatrixFrameWith
      (‖(eT.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)‖⁻¹ ^ (2 * (1 / 2 : ℝ) ^ n))
      (‖T‖ ^ (2 * (1 / 2 : ℝ) ^ n)) (fun k ↦ iteratedSqrt n T (E k)) := by
  intro eT
  have heT_coe : (eT : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) = T :=
    ContinuousLinearEquiv.coe_ofBijective T _ _
  have heT_pos : (eT : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r).IsPositive := heT_coe ▸ hT_pos
  have heT_adj : IsMatrixAdjointable (eT : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) :=
    heT_coe ▸ hT_adj
  have hbij_n := (bijective_iteratedSqrt_iff heT_pos n).mpr eT.bijective
  have hframe :=
    hE.isMatrixFrameWith_map hbij_n (isMatrixAdjointable_iteratedSqrt heT_pos heT_adj n)
  dsimp only at hframe
  have hlow_eq :
      ‖(((ContinuousLinearEquiv.ofBijective
        (iteratedSqrt n (eT : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r))
        (LinearMap.ker_eq_bot.mpr hbij_n.1) (LinearMap.range_eq_top.mpr hbij_n.2)).symm :
          MatrixL2 G μ s r ≃L[ℂ] MatrixL2 G μ s r) :
          MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)‖⁻¹ ^ 2 =
        ‖(eT.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)‖⁻¹ ^ (2 * (1 / 2 : ℝ) ^ n) := by
    rw [norm_coe_symm_ofBijective_iteratedSqrt heT_pos n,
      ← Real.inv_rpow (norm_nonneg _), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (inv_nonneg.mpr (norm_nonneg _))]
    exact congrArg _ (by ring)
  have hup_eq :
      ‖iteratedSqrt n (eT : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)‖ ^ 2 =
        ‖T‖ ^ (2 * (1 / 2 : ℝ) ^ n) := by
    rw [heT_coe, norm_iteratedSqrt hT_pos n, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (norm_nonneg T)]
    exact congrArg _ (by ring)
  rw [hlow_eq, hup_eq] at hframe
  simpa only [heT_coe] using hframe

/-- As `n → ∞`, the lower frame bound `‖eT.symm‖⁻¹ ^ (2 * (1 / 2) ^ n)` converges to `1`. -/
theorem tendsto_iteratedSqrt_lowerFrameBound [NeZero s] {ι : Type*} [Nonempty ι]
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E)
    {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} (hT_bij : Function.Bijective T) :
    let eT := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hT_bij.1)
      (LinearMap.range_eq_top.mpr hT_bij.2)
    Tendsto (fun n : ℕ ↦
      ‖(eT.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)‖⁻¹ ^ (2 * (1 / 2 : ℝ) ^ n))
      atTop (𝓝 1) := by
  intro eT
  exact tendsto_const_rpow_two_mul_half_pow
    (inv_pos.mpr (norm_pos_and_symm_norm_pos_of_orthonormal hE hT_bij).2)

/-- As `n → ∞`, the upper frame bound `‖T‖ ^ (2 * (1 / 2) ^ n)` converges to `1`. -/
theorem tendsto_iteratedSqrt_upperFrameBound [NeZero s] {ι : Type*} [Nonempty ι]
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E)
    {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} (hT_bij : Function.Bijective T) :
    Tendsto (fun n : ℕ ↦ ‖T‖ ^ (2 * (1 / 2 : ℝ) ^ n)) atTop (𝓝 1) :=
  tendsto_const_rpow_two_mul_half_pow (norm_pos_and_symm_norm_pos_of_orthonormal hE hT_bij).1

/-- Combined iterated-square-root frame bounds and convergence to `(1, 1)` as `n → ∞`. -/
theorem isMatrixFrameWith_iteratedSqrt_and_tendsto [NeZero s] {ι : Type*} [Nonempty ι]
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E)
    {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} (hT_bij : Function.Bijective T)
    (hT_adj : IsMatrixAdjointable T) (hT_pos : T.IsPositive) :
    let eT := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hT_bij.1)
      (LinearMap.range_eq_top.mpr hT_bij.2)
    (∀ n : ℕ, IsMatrixFrameWith
      (‖(eT.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)‖⁻¹ ^ (2 * (1 / 2 : ℝ) ^ n))
      (‖T‖ ^ (2 * (1 / 2 : ℝ) ^ n)) (fun k ↦ iteratedSqrt n T (E k))) ∧
    Tendsto (fun n : ℕ ↦
      ‖(eT.symm : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)‖⁻¹ ^ (2 * (1 / 2 : ℝ) ^ n))
      atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ ↦ ‖T‖ ^ (2 * (1 / 2 : ℝ) ^ n)) atTop (𝓝 1) :=
  ⟨isMatrixFrameWith_iteratedSqrt hE hT_bij hT_adj hT_pos,
    tendsto_iteratedSqrt_lowerFrameBound hE hT_bij,
    tendsto_iteratedSqrt_upperFrameBound hE hT_bij⟩

/-! ### 4. Norm Rescaling, Loewner Dominance, Self-Adjoint, and General Operators -/

/-- For any nonzero bounded operator `T` and matrix-valued orthonormal basis `E`,
`k ↦ ((‖T‖ : ℂ) • 1) (E k)` is a matrix-valued Riesz basis. -/
theorem isMatrixRieszBasis_norm_smul_one {ι : Type*} {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT0 : T ≠ 0) {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) :
    IsMatrixRieszBasis
      (fun k ↦ ((‖T‖ : ℂ) • (1 : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)) (E k)) := by
  have hc : (‖T‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hT0).ne'
  let u : (MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)ˣ :=
    { val := (‖T‖ : ℂ) • 1, inv := (‖T‖ : ℂ)⁻¹ • 1
      val_inv := by rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hc, one_smul]
      inv_val := by rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ hc, one_smul] }
  exact hE.isMatrixRieszBasis_map (ContinuousLinearMap.isUnit_iff_bijective.mp ⟨u, rfl⟩)
    (isMatrixAdjointable_one.smul (‖T‖ : ℂ))

/-- If `E` is a matrix-valued orthonormal basis on a nontrivial matrix space (`s ≠ 0`) over a
nonempty index type and `k ↦ T (E k)` is a matrix-valued Riesz basis, then `T ≠ 0` and
`k ↦ ((‖T‖ : ℂ) • 1) (E k)` is also a matrix-valued Riesz basis. -/
theorem isMatrixRieszBasis_norm_smul_one_of_isMatrixRieszBasis [NeZero s] {ι : Type*} [Nonempty ι]
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E)
    {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hR : IsMatrixRieszBasis (fun k ↦ T (E k))) :
    T ≠ 0 ∧ IsMatrixRieszBasis
      (fun k ↦ ((‖T‖ : ℂ) • (1 : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)) (E k)) := by
  have hT0 : T ≠ 0 := by
    rintro rfl
    rcases hR with ⟨U, E', hE', hU_bij, -, hEq⟩
    obtain ⟨k₀⟩ := ‹Nonempty ι›
    have hE'0 : E' k₀ = 0 := hU_bij.1 (by simpa using (hEq k₀).symm)
    have htr := congrArg Matrix.trace (hE'0 ▸ hE'.1 k₀)
    simp only [matrixInner_zero_left, Matrix.trace_zero, Matrix.trace_one, Fintype.card_fin] at htr
    exact (Nat.cast_ne_zero.mpr (NeZero.ne s)) htr.symm
  exact ⟨hT0, isMatrixRieszBasis_norm_smul_one hT0 hE⟩

/-- For any positive bounded operator `T` and every `f : MatrixL2 G μ s r`,
`0 ≤ re (tr (matrixInner (T f) f)) ≤ re (tr (matrixInner (((‖T‖ : ℂ) • 1) f) f))`. -/
theorem re_trace_matrixInner_le_norm_smul_one {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT_pos : T.IsPositive) (f : MatrixL2 G μ s r) :
    0 ≤ RCLike.re (matrixInner (T f) f).trace ∧
      RCLike.re (matrixInner (T f) f).trace ≤
        RCLike.re (matrixInner
          (((‖T‖ : ℂ) • (1 : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r)) f) f).trace := by
  refine ⟨by rw [trace_matrixInner]; exact hT_pos.re_inner_nonneg_right f, ?_⟩
  have hpos := (isPositive_norm_smul_one_sub hT_pos).re_inner_nonneg_right f
  rw [trace_matrixInner, trace_matrixInner]
  rwa [sub_apply, inner_sub_right, map_sub, sub_nonneg] at hpos

/-- If `T` and `Ω` are positive matrix-adjointable bounded operators, `k ↦ T (E k)` is a
matrix-valued Riesz basis for a matrix-valued orthonormal basis `E`, and
`re (tr (matrixInner (T f) f)) ≤ re (tr (matrixInner (Ω f) f))` for every `f`, then
`k ↦ Ω (E k)` is also a matrix-valued Riesz basis. -/
theorem isMatrixRieszBasis_of_re_trace_matrixInner_le {ι : Type*}
    {T Ω : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT_pos : T.IsPositive) (hT_adj : IsMatrixAdjointable T)
    (hΩ_pos : Ω.IsPositive) (hΩ_adj : IsMatrixAdjointable Ω)
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E)
    (hRiesz : IsMatrixRieszBasis (fun k ↦ T (E k)))
    (hle : ∀ f : MatrixL2 G μ s r,
      RCLike.re (matrixInner (T f) f).trace ≤ RCLike.re (matrixInner (Ω f) f).trace) :
    IsMatrixRieszBasis (fun k ↦ Ω (E k)) := by
  have hT_bij : Function.Bijective T := (isMatrixRieszBasis_map_iff_bijective hE hT_adj).mp hRiesz
  have hsub_pos : (Ω - T).IsPositive := by
    rw [ContinuousLinearMap.isPositive_def']
    refine ⟨hΩ_pos.isSelfAdjoint.sub hT_pos.isSelfAdjoint, fun f ↦ ?_⟩
    change 0 ≤ RCLike.re ⟪(Ω - T) f, f⟫_ℂ
    rw [inner_re_symm, sub_apply, inner_sub_right, map_sub, sub_nonneg]
    simpa only [trace_matrixInner] using hle f
  exact hE.isMatrixRieszBasis_map
    (bijective_of_isPositive_sub_of_bijective hT_pos hΩ_pos hsub_pos hT_bij)
    hΩ_adj

/-- For any self-adjoint matrix-adjointable operator `T` and matrix-valued orthonormal basis `E`,
`k ↦ (1 + T ^ 2) (E k)` is a matrix-valued Riesz basis. -/
theorem isMatrixRieszBasis_one_add_sq {ι : Type*} {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT_sa : IsSelfAdjoint T) (hT_adj : IsMatrixAdjointable T)
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) :
    IsMatrixRieszBasis (fun k ↦ (1 + T ^ 2 : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r) (E k)) :=
  isMatrixRieszBasis_one_add_of_isPositive
    (isPositive_sq_of_isSelfAdjoint hT_sa) (hT_adj.pow 2) hE

/-- For a self-adjoint matrix-adjointable operator `T`, `jordanPosPart T` is matrix-adjointable. -/
theorem isMatrixAdjointable_jordanPosPart {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT_sa : IsSelfAdjoint T) (hT_adj : IsMatrixAdjointable T) :
    IsMatrixAdjointable (jordanPosPart T) := by
  rw [jordanPosPart_def]
  exact ((isMatrixAdjointable_cfcSqrt (isPositive_sq_of_isSelfAdjoint hT_sa)
    (hT_adj.pow 2)).add hT_adj).smul (1 / 2 : ℂ)

/-- For a self-adjoint matrix-adjointable operator `T`, `jordanNegPart T` is matrix-adjointable. -/
theorem isMatrixAdjointable_jordanNegPart {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT_sa : IsSelfAdjoint T) (hT_adj : IsMatrixAdjointable T) :
    IsMatrixAdjointable (jordanNegPart T) := by
  rw [jordanNegPart_def]
  exact ((isMatrixAdjointable_cfcSqrt (isPositive_sq_of_isSelfAdjoint hT_sa)
    (hT_adj.pow 2)).sub hT_adj).smul (1 / 2 : ℂ)

/-- For any self-adjoint matrix-adjointable operator `T` and matrix-valued orthonormal basis `E`,
`k ↦ (1 + jordanPosPart T) (E k)` is a matrix-valued Riesz basis. -/
theorem isMatrixRieszBasis_one_add_jordanPosPart {ι : Type*}
    {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} (hT_sa : IsSelfAdjoint T)
    (hT_adj : IsMatrixAdjointable T) {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) :
    IsMatrixRieszBasis (fun k ↦ (1 + jordanPosPart T) (E k)) :=
  hE.isMatrixRieszBasis_map (bijective_one_add_jordanPosPart hT_sa)
    (isMatrixAdjointable_one.add (isMatrixAdjointable_jordanPosPart hT_sa hT_adj))

/-- For any self-adjoint matrix-adjointable operator `T` and matrix-valued orthonormal basis `E`,
`k ↦ (1 + jordanNegPart T) (E k)` is a matrix-valued Riesz basis. -/
theorem isMatrixRieszBasis_one_add_jordanNegPart {ι : Type*}
    {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} (hT_sa : IsSelfAdjoint T)
    (hT_adj : IsMatrixAdjointable T) {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) :
    IsMatrixRieszBasis (fun k ↦ (1 + jordanNegPart T) (E k)) :=
  hE.isMatrixRieszBasis_map (bijective_one_add_jordanNegPart hT_sa)
    (isMatrixAdjointable_one.add (isMatrixAdjointable_jordanNegPart hT_sa hT_adj))

/-- Both `1 + jordanPosPart T` and `1 + jordanNegPart T` map `E` to matrix-valued Riesz bases
whenever `T` is self-adjoint and matrix-adjointable. -/
theorem isMatrixRieszBasis_jordan_pair {ι : Type*} {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT_sa : IsSelfAdjoint T) (hT_adj : IsMatrixAdjointable T)
    {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) :
    IsMatrixRieszBasis (fun k ↦ (1 + jordanPosPart T) (E k)) ∧
      IsMatrixRieszBasis (fun k ↦ (1 + jordanNegPart T) (E k)) :=
  ⟨isMatrixRieszBasis_one_add_jordanPosPart hT_sa hT_adj hE,
    isMatrixRieszBasis_one_add_jordanNegPart hT_sa hT_adj hE⟩

/-- For a self-adjoint matrix-adjointable contraction `T` (`‖T‖ ≤ 1`) and matrix-valued orthonormal
basis `E`, `k ↦ (T + I • CFC.sqrt (1 - T ^ 2)) (E k)` is a matrix-valued Riesz basis. -/
theorem isMatrixRieszBasis_add_I_smul_cfcSqrt_one_sub_sq {ι : Type*}
    {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} (hT_sa : IsSelfAdjoint T) (hT_norm : ‖T‖ ≤ 1)
    (hT_adj : IsMatrixAdjointable T) {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) :
    IsMatrixRieszBasis (fun k ↦ (T + Complex.I • CFC.sqrt (1 - T ^ 2)) (E k)) :=
  hE.isMatrixRieszBasis_map
    (bijective_add_I_smul_cfcSqrt_one_sub_sq hT_sa hT_norm)
    (hT_adj.add ((isMatrixAdjointable_cfcSqrt
      (isPositive_one_sub_sq hT_sa hT_norm)
      (isMatrixAdjointable_one.sub (hT_adj.pow 2))).smul Complex.I))

/-- For a self-adjoint matrix-adjointable contraction `T` (`‖T‖ ≤ 1`) and matrix-valued orthonormal
basis `E`, `k ↦ (T - I • CFC.sqrt (1 - T ^ 2)) (E k)` is a matrix-valued Riesz basis. -/
theorem isMatrixRieszBasis_sub_I_smul_cfcSqrt_one_sub_sq {ι : Type*}
    {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} (hT_sa : IsSelfAdjoint T) (hT_norm : ‖T‖ ≤ 1)
    (hT_adj : IsMatrixAdjointable T) {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) :
    IsMatrixRieszBasis (fun k ↦ (T - Complex.I • CFC.sqrt (1 - T ^ 2)) (E k)) :=
  hE.isMatrixRieszBasis_map
    (bijective_sub_I_smul_cfcSqrt_one_sub_sq hT_sa hT_norm)
    (hT_adj.sub ((isMatrixAdjointable_cfcSqrt
      (isPositive_one_sub_sq hT_sa hT_norm)
      (isMatrixAdjointable_one.sub (hT_adj.pow 2))).smul Complex.I))

/-- Unitary Riesz-basis pair for a self-adjoint matrix-adjointable contraction `T` (`‖T‖ ≤ 1`). -/
theorem isMatrixRieszBasis_add_and_sub_I_smul_cfcSqrt_one_sub_sq {ι : Type*}
    {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} (hT_sa : IsSelfAdjoint T) (hT_norm : ‖T‖ ≤ 1)
    (hT_adj : IsMatrixAdjointable T) {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) :
    IsMatrixRieszBasis (fun k ↦ (T + Complex.I • CFC.sqrt (1 - T ^ 2)) (E k)) ∧
      IsMatrixRieszBasis (fun k ↦ (T - Complex.I • CFC.sqrt (1 - T ^ 2)) (E k)) :=
  ⟨isMatrixRieszBasis_add_I_smul_cfcSqrt_one_sub_sq hT_sa hT_norm hT_adj hE,
    isMatrixRieszBasis_sub_I_smul_cfcSqrt_one_sub_sq hT_sa hT_norm hT_adj hE⟩

/-- For a nonzero self-adjoint matrix-adjointable operator `T` and matrix-valued orthonormal basis
`E`, `k ↦ ((1 / ‖T‖) • (T + I • CFC.sqrt (‖T‖ ^ 2 • 1 - T ^ 2))) (E k)` is a Riesz basis. -/
theorem isMatrixRieszBasis_inv_norm_smul_add_I_smul_cfcSqrt {ι : Type*}
    {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} (hT_sa : IsSelfAdjoint T) (hT0 : T ≠ 0)
    (hT_adj : IsMatrixAdjointable T) {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) :
    IsMatrixRieszBasis (fun k ↦
      ((1 / (‖T‖ : ℂ)) • (T + Complex.I • CFC.sqrt ((‖T‖ : ℂ) ^ 2 • 1 - T ^ 2))) (E k)) :=
  hE.isMatrixRieszBasis_map
    (bijective_inv_norm_smul_add_I_smul_cfcSqrt hT_sa hT0)
    ((hT_adj.add ((isMatrixAdjointable_cfcSqrt
      (isPositive_norm_sq_smul_one_sub_sq hT_sa)
      ((isMatrixAdjointable_one.smul ((‖T‖ : ℂ) ^ 2)).sub (hT_adj.pow 2))).smul Complex.I)).smul
      (1 / (‖T‖ : ℂ)))

/-- For a nonzero self-adjoint matrix-adjointable operator `T` and matrix-valued orthonormal basis
`E`, `k ↦ ((1 / ‖T‖) • (T - I • CFC.sqrt (‖T‖ ^ 2 • 1 - T ^ 2))) (E k)` is a Riesz basis. -/
theorem isMatrixRieszBasis_inv_norm_smul_sub_I_smul_cfcSqrt {ι : Type*}
    {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} (hT_sa : IsSelfAdjoint T) (hT0 : T ≠ 0)
    (hT_adj : IsMatrixAdjointable T) {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) :
    IsMatrixRieszBasis (fun k ↦
      ((1 / (‖T‖ : ℂ)) • (T - Complex.I • CFC.sqrt ((‖T‖ : ℂ) ^ 2 • 1 - T ^ 2))) (E k)) :=
  hE.isMatrixRieszBasis_map
    (bijective_inv_norm_smul_sub_I_smul_cfcSqrt hT_sa hT0)
    ((hT_adj.sub ((isMatrixAdjointable_cfcSqrt
      (isPositive_norm_sq_smul_one_sub_sq hT_sa)
      ((isMatrixAdjointable_one.smul ((‖T‖ : ℂ) ^ 2)).sub (hT_adj.pow 2))).smul Complex.I)).smul
      (1 / (‖T‖ : ℂ)))

/-- Unitary Riesz-basis pair constructed from any nonzero self-adjoint matrix-adjointable bounded
operator `T` on `MatrixL2 G μ s r`. -/
theorem isMatrixRieszBasis_inv_norm_smul_add_and_sub_I_smul_cfcSqrt {ι : Type*}
    {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r} (hT_sa : IsSelfAdjoint T) (hT0 : T ≠ 0)
    (hT_adj : IsMatrixAdjointable T) {E : ι → MatrixL2 G μ s r} (hE : IsMatrixOrthonormalBasis E) :
    IsMatrixRieszBasis (fun k ↦
      ((1 / (‖T‖ : ℂ)) • (T + Complex.I • CFC.sqrt ((‖T‖ : ℂ) ^ 2 • 1 - T ^ 2))) (E k)) ∧
    IsMatrixRieszBasis (fun k ↦
      ((1 / (‖T‖ : ℂ)) • (T - Complex.I • CFC.sqrt ((‖T‖ : ℂ) ^ 2 • 1 - T ^ 2))) (E k)) :=
  ⟨isMatrixRieszBasis_inv_norm_smul_add_I_smul_cfcSqrt hT_sa hT0 hT_adj hE,
    isMatrixRieszBasis_inv_norm_smul_sub_I_smul_cfcSqrt hT_sa hT0 hT_adj hE⟩

/-- First Cartesian-unitary Riesz-basis construction (`Ω₁`) when `T + T† ≠ 0`. -/
theorem isMatrixRieszBasis_omega1 {ι : Type*} {E : ι → MatrixL2 G μ s r}
    (hE : IsMatrixOrthonormalBasis E) {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT_adj : IsMatrixAdjointable T) (hplus : T + T† ≠ 0) :
    IsMatrixRieszBasis (fun k ↦ ((1 / (‖T + T†‖ : ℂ)) •
      (T + T† + Complex.I • CFC.sqrt ((‖T + T†‖ : ℂ) ^ 2 • 1 - (T + T†) ^ 2))) (E k)) :=
  isMatrixRieszBasis_inv_norm_smul_add_I_smul_cfcSqrt
    (isSelfAdjoint_add_adjoint T) hplus
    (hT_adj.add (IsMatrixAdjointable.adjoint.mpr hT_adj)) hE

/-- Second Cartesian-unitary Riesz-basis construction (`Ω₂`) when `T + T† ≠ 0`. -/
theorem isMatrixRieszBasis_omega2 {ι : Type*} {E : ι → MatrixL2 G μ s r}
    (hE : IsMatrixOrthonormalBasis E) {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT_adj : IsMatrixAdjointable T) (hplus : T + T† ≠ 0) :
    IsMatrixRieszBasis (fun k ↦ ((1 / (‖T + T†‖ : ℂ)) •
      (T + T† - Complex.I • CFC.sqrt ((‖T + T†‖ : ℂ) ^ 2 • 1 - (T + T†) ^ 2))) (E k)) :=
  isMatrixRieszBasis_inv_norm_smul_sub_I_smul_cfcSqrt
    (isSelfAdjoint_add_adjoint T) hplus
    (hT_adj.add (IsMatrixAdjointable.adjoint.mpr hT_adj)) hE

/-- Third Cartesian-unitary Riesz-basis construction (`Ω₃`) when `T - T† ≠ 0`. -/
theorem isMatrixRieszBasis_omega3 {ι : Type*} {E : ι → MatrixL2 G μ s r}
    (hE : IsMatrixOrthonormalBasis E) {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT_adj : IsMatrixAdjointable T) (hminus : T - T† ≠ 0) :
    IsMatrixRieszBasis (fun k ↦ ((-Complex.I / (‖T - T†‖ : ℂ)) •
      (T - T† - CFC.sqrt ((‖T - T†‖ : ℂ) ^ 2 • 1 + (T - T†) ^ 2))) (E k)) := by
  have hsub_adj := hT_adj.sub (IsMatrixAdjointable.adjoint.mpr hT_adj)
  exact hE.isMatrixRieszBasis_map
    (bijective_neg_I_div_norm_smul_sub_cfcSqrt hminus)
    ((hsub_adj.sub (isMatrixAdjointable_cfcSqrt
      (isPositive_norm_sq_smul_one_add_sub_adjoint_sq T)
      ((isMatrixAdjointable_one.smul ((‖T - T†‖ : ℂ) ^ 2)).add (hsub_adj.pow 2)))).smul
      (-Complex.I / (‖T - T†‖ : ℂ)))

/-- Fourth Cartesian-unitary Riesz-basis construction (`Ω₄`) when `T - T† ≠ 0`. -/
theorem isMatrixRieszBasis_omega4 {ι : Type*} {E : ι → MatrixL2 G μ s r}
    (hE : IsMatrixOrthonormalBasis E) {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT_adj : IsMatrixAdjointable T) (hminus : T - T† ≠ 0) :
    IsMatrixRieszBasis (fun k ↦ ((-Complex.I / (‖T - T†‖ : ℂ)) •
      (T - T† + CFC.sqrt ((‖T - T†‖ : ℂ) ^ 2 • 1 + (T - T†) ^ 2))) (E k)) := by
  have hsub_adj := hT_adj.sub (IsMatrixAdjointable.adjoint.mpr hT_adj)
  exact hE.isMatrixRieszBasis_map
    (bijective_neg_I_div_norm_smul_add_cfcSqrt hminus)
    ((hsub_adj.add (isMatrixAdjointable_cfcSqrt
      (isPositive_norm_sq_smul_one_add_sub_adjoint_sq T)
      ((isMatrixAdjointable_one.smul ((‖T - T†‖ : ℂ) ^ 2)).add (hsub_adj.pow 2)))).smul
      (-Complex.I / (‖T - T†‖ : ℂ)))

/-- Combined four-operator Cartesian-unitary Riesz-basis theorem when `T + T† ≠ 0` and
`T - T† ≠ 0`. -/
theorem isMatrixRieszBasis_omega_four {ι : Type*} {E : ι → MatrixL2 G μ s r}
    (hE : IsMatrixOrthonormalBasis E) {T : MatrixL2 G μ s r →L[ℂ] MatrixL2 G μ s r}
    (hT_adj : IsMatrixAdjointable T) (hplus : T + T† ≠ 0) (hminus : T - T† ≠ 0) :
    IsMatrixRieszBasis (fun k ↦ ((1 / (‖T + T†‖ : ℂ)) •
      (T + T† + Complex.I • CFC.sqrt ((‖T + T†‖ : ℂ) ^ 2 • 1 - (T + T†) ^ 2))) (E k)) ∧
    IsMatrixRieszBasis (fun k ↦ ((1 / (‖T + T†‖ : ℂ)) •
      (T + T† - Complex.I • CFC.sqrt ((‖T + T†‖ : ℂ) ^ 2 • 1 - (T + T†) ^ 2))) (E k)) ∧
    IsMatrixRieszBasis (fun k ↦ ((-Complex.I / (‖T - T†‖ : ℂ)) •
      (T - T† - CFC.sqrt ((‖T - T†‖ : ℂ) ^ 2 • 1 + (T - T†) ^ 2))) (E k)) ∧
    IsMatrixRieszBasis (fun k ↦ ((-Complex.I / (‖T - T†‖ : ℂ)) •
      (T - T† + CFC.sqrt ((‖T - T†‖ : ℂ) ^ 2 • 1 + (T - T†) ^ 2))) (E k)) :=
  ⟨isMatrixRieszBasis_omega1 hE hT_adj hplus, isMatrixRieszBasis_omega2 hE hT_adj hplus,
    isMatrixRieszBasis_omega3 hE hT_adj hminus, isMatrixRieszBasis_omega4 hE hT_adj hminus⟩

end Constructions
end Papers.arxiv_2410_09446
end

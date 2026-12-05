module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Noschese, Lothar Reichel,
   "Communication in Multiplex Transportation Networks", arXiv:2409.05575,
   https://arxiv.org/abs/2409.05575. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import PaperLib.NumericalAnalysis.LinearAlgebra.ExpTail
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
public import Mathlib.Analysis.InnerProductSpace.Defs
public import TauCeti.Analysis.Matrix.Exponential.Derivative
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Unstructured and Structured Perron Sensitivity and Exponential Adjoint Identity

This module formalizes the Perron-root conditioning and Wilkinson sensitivity analysis from
Section 2 and the Fréchet-derivative adjoint sensitivity identity for `exp_0 = expTail 1` from
Section 4.1 of Noschese and Reichel, *Communication in Multiplex Transportation Networks*
(`arXiv:2409.05575`).

## Main declarations

* `Papers.arxiv_2409_05575.perronCond`: unstructured Perron-root condition number
  `1 / (y ⬝ᵥ x)`, with positivity, `1 ≤ perronCond A`, and `perronCond A = 1` for symmetric `A`.
* `Papers.arxiv_2409_05575.sparsityProj_nonneg`,
  `Papers.arxiv_2409_05575.frobenius_norm_sub_sparsityProj_le`,
  `Papers.arxiv_2409_05575.frobenius_norm_sub_eq_sparsityProj_iff`: projection onto the
  nonnegative cone with sparsity pattern `S`.
* `Papers.arxiv_2409_05575.structPerronCond`: structured Perron-root condition number
  `‖sparsityProj S (wilkinsonMatrix A)‖_F / (y ⬝ᵥ x)` and `structPerronCond A S ≤ perronCond A`.
* `Papers.arxiv_2409_05575.abs_dotProduct_mulVec_div_le_perronCond_of_frobenius`,
  `Papers.arxiv_2409_05575.abs_dotProduct_mulVec_div_le_perronCond_of_l2_opNorm`,
  `Papers.arxiv_2409_05575.dotProduct_wilkinsonMatrix_mulVec_div_eq_perronCond`,
  `Papers.arxiv_2409_05575.hasDerivWithinAt_perronRoot_wilkinsonMatrix`: unstructured Wilkinson
  sensitivity bounds and optimality in the Frobenius and Euclidean spectral norms.
* `Papers.arxiv_2409_05575.dotProduct_mulVec_eq_frobenius_inner`,
  `Papers.arxiv_2409_05575.abs_dotProduct_mulVec_div_le_structPerronCond`,
  `Papers.arxiv_2409_05575.structWilkinsonPerturb_optimal`: structured Wilkinson sensitivity
  bound and optimal nonnegative structured perturbation attaining `structPerronCond A S`.
* `Papers.arxiv_2409_05575.hasFDerivAt_expTail_one`, `Papers.arxiv_2409_05575.exp_transpose`,
  `Papers.arxiv_2409_05575.dotProduct_one_expFDeriv_single_mulVec_one`: Fréchet derivative of
  `expTail 1` and the adjoint sensitivity identity for entrywise perturbations.

## Source correspondence

* Section 2 (lines 277–325 of `main.tex`): `perronCond`,
  `sparsityProj_nonneg`, `frobenius_norm_sub_sparsityProj_le`,
  `frobenius_norm_sub_eq_sparsityProj_iff`, `structPerronCond`, unstructured and structured
  Wilkinson sensitivity bounds and optimality.
* Section 4.1 (lines 678–690 of `main.tex`):
  `hasFDerivAt_expTail_one`, `exp_transpose`, `dotProduct_one_expFDeriv_single_mulVec_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_05575

open scoped Matrix InnerProductSpace

/-! ### 1. Perron condition numbers and unstructured/structured Wilkinson sensitivity -/

section PerronConditioning

variable {ι : Type*} [Fintype ι]

/-- The unstructured Perron-root condition number `κ(ρ) = 1 / (y ⬝ᵥ x)`, where `y = perronVec Aᵀ`
and `x = perronVec A` are the unit-L2-norm left and right Perron eigenvectors of `A`. -/
noncomputable def perronCond (A : Matrix ι ι ℝ) : ℝ :=
  1 / (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A)

/-- Definitional unfolding of `perronCond`. -/
theorem perronCond_def (A : Matrix ι ι ℝ) :
    perronCond A = 1 / (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) := rfl

/-- For an irreducible real matrix on a nonempty finite index type, `0 < perronCond A`. -/
theorem perronCond_pos [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    0 < perronCond A :=
  div_pos one_pos (Matrix.dotProduct_perronVec_transpose_pos hA)

/-- For an irreducible real matrix on a nonempty finite index type, `1 ≤ perronCond A`, since
`y ⬝ᵥ x ≤ ‖y‖₂ * ‖x‖₂ = 1`. -/
theorem one_le_perronCond [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    1 ≤ perronCond A := by
  have hyx_pos : 0 < Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A :=
    Matrix.dotProduct_perronVec_transpose_pos hA
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (Matrix.perronVec Aᵀ) (Matrix.perronVec A)
  have hyy : ∑ i : ι, Matrix.perronVec Aᵀ i ^ 2 = 1 := by
    simpa [dotProduct, sq] using Matrix.perronVec_dotProduct_self hA.transpose
  have hxx : ∑ i : ι, Matrix.perronVec A i ^ 2 = 1 := by
    simpa [dotProduct, sq] using Matrix.perronVec_dotProduct_self hA
  rw [hyy, hxx, mul_one] at hcs
  have hyx_le : Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A ≤ 1 := by
    change ∑ i : ι, Matrix.perronVec Aᵀ i * Matrix.perronVec A i ≤ 1
    nlinarith [hyx_pos]
  rw [perronCond_def, le_div_iff₀ hyx_pos, one_mul]
  exact hyx_le

/-- For an irreducible symmetric real matrix on a nonempty finite index type, `perronCond A = 1`. -/
theorem perronCond_eq_one_of_isSymm [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (hAs : A.IsSymm) :
    perronCond A = 1 := by
  rw [perronCond_def, hAs.eq, Matrix.perronVec_dotProduct_self hA, div_one]

/-- Coordinatewise projection onto a sparsity pattern `S` preserves entrywise nonnegativity. -/
theorem sparsityProj_nonneg {m n : Type*} (S : Set (m × n)) [DecidablePred (· ∈ S)]
    {M : Matrix m n ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    ∀ i j, 0 ≤ Matrix.sparsityProj S M i j := by
  intro i j
  simp only [Matrix.sparsityProj_apply]
  split_ifs
  · exact hM i j
  · exact le_rfl

/-- Best-approximation property in the Frobenius norm for the sparsity subspace `S`:
`‖M - sparsityProj S M‖_F ≤ ‖M - V‖_F` for every `V ∈ Matrix.sparsitySubmodule ℝ S`. -/
theorem frobenius_norm_sub_sparsityProj_le {m n : Type*} [Fintype m] [Fintype n]
    (S : Set (m × n)) [DecidablePred (· ∈ S)] (M : Matrix m n ℝ) {V : Matrix m n ℝ}
    (hV : V ∈ Matrix.sparsitySubmodule ℝ S) :
    open scoped Matrix.Norms.Frobenius in
    ‖M - Matrix.sparsityProj S M‖ ≤ ‖M - V‖ := by
  rw [Matrix.sub_sparsityProj_eq_sparsityComplProj]
  exact Matrix.frobenius_norm_sparsityComplProj_le_of_mem_sparsitySubmodule S M hV

/-- Uniqueness of the Frobenius best approximation onto `Matrix.sparsitySubmodule ℝ S`:
`‖M - V‖_F = ‖M - sparsityProj S M‖_F` if and only if `V = sparsityProj S M`. -/
theorem frobenius_norm_sub_eq_sparsityProj_iff {m n : Type*} [Fintype m] [Fintype n]
    (S : Set (m × n)) [DecidablePred (· ∈ S)] (M : Matrix m n ℝ) {V : Matrix m n ℝ}
    (hV : V ∈ Matrix.sparsitySubmodule ℝ S) :
    open scoped Matrix.Norms.Frobenius in
    ‖M - V‖ = ‖M - Matrix.sparsityProj S M‖ ↔ V = Matrix.sparsityProj S M := by
  rw [Matrix.sub_sparsityProj_eq_sparsityComplProj]
  exact Matrix.frobenius_norm_sub_eq_sparsityComplProj_iff S M hV

/-- The structured Perron-root condition number
`κ^{struct}(ρ) = ‖sparsityProj S (wilkinsonMatrix A)‖_F / (y ⬝ᵥ x)`. -/
noncomputable def structPerronCond (A : Matrix ι ι ℝ) (S : Set (ι × ι))
    [DecidablePred (· ∈ S)] : ℝ :=
  open scoped Matrix.Norms.Frobenius in
  ‖Matrix.sparsityProj S (Matrix.wilkinsonMatrix A)‖ /
    (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A)

/-- Definitional unfolding of `structPerronCond`. -/
theorem structPerronCond_def (A : Matrix ι ι ℝ) (S : Set (ι × ι)) [DecidablePred (· ∈ S)] :
    structPerronCond A S =
      (open scoped Matrix.Norms.Frobenius in
        ‖Matrix.sparsityProj S (Matrix.wilkinsonMatrix A)‖) /
        (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) := rfl

/-- Nonnegativity of the structured Perron-root condition number. -/
theorem structPerronCond_nonneg (A : Matrix ι ι ℝ) (S : Set (ι × ι)) [DecidablePred (· ∈ S)] :
    0 ≤ structPerronCond A S := by
  open scoped Matrix.Norms.Frobenius in
  refine div_nonneg (norm_nonneg _) ?_
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (Matrix.perronVec_nonneg Aᵀ i) (Matrix.perronVec_nonneg A i)

/-- Relation `κ^{struct}(ρ) = κ(ρ) * ‖sparsityProj S (wilkinsonMatrix A)‖_F`. -/
theorem structPerronCond_eq_perronCond_mul (A : Matrix ι ι ℝ) (S : Set (ι × ι))
    [DecidablePred (· ∈ S)] :
    structPerronCond A S =
      perronCond A *
        (open scoped Matrix.Norms.Frobenius in
          ‖Matrix.sparsityProj S (Matrix.wilkinsonMatrix A)‖) := by
  rw [structPerronCond_def, perronCond_def, one_div, mul_comm, div_eq_mul_inv]

/-- For an irreducible real matrix on a nonempty finite index type, the Wilkinson matrix
`W = y xᵀ` has unit Frobenius norm. -/
theorem frobenius_norm_wilkinsonMatrix_eq_one [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) :
    open scoped Matrix.Norms.Frobenius in
    ‖Matrix.wilkinsonMatrix A‖ = 1 := by
  open scoped Matrix.Norms.Frobenius in
  have hsq : ‖Matrix.wilkinsonMatrix A‖ ^ 2 = 1 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    have hsum : (∑ i : ι, ∑ j : ι, ‖Matrix.wilkinsonMatrix A i j‖ ^ (2 : ℝ)) =
        (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec Aᵀ) *
          (Matrix.perronVec A ⬝ᵥ Matrix.perronVec A) := by
      simp only [Matrix.wilkinsonMatrix_apply, Real.norm_eq_abs, Real.rpow_two, sq_abs, mul_pow]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, dotProduct, sq]
    rw [hsum, Matrix.perronVec_dotProduct_self hA.transpose,
      Matrix.perronVec_dotProduct_self hA, mul_one]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (Matrix.wilkinsonMatrix A)])

/-- For an irreducible real matrix on a nonempty finite index type, the Wilkinson matrix
`W = y xᵀ` has unit Euclidean spectral (`ℓ²`) operator norm. -/
theorem l2_opNorm_wilkinsonMatrix_eq_one [Nonempty ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) :
    open scoped Matrix.Norms.L2Operator in
    ‖Matrix.wilkinsonMatrix A‖ = 1 := by
  open scoped Matrix.Norms.L2Operator in
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (Matrix.perronVec A)
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (Matrix.perronVec Aᵀ)
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [x, Real.norm_eq_abs, sq_abs, dotProduct, sq] using
        Matrix.perronVec_dotProduct_self hA
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg x])
  have hy_norm : ‖y‖ = 1 := by
    have hsq : ‖y‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [y, Real.norm_eq_abs, sq_abs, dotProduct, sq] using
        Matrix.perronVec_dotProduct_self hA.transpose
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg y])
  have hmulVec (v : EuclideanSpace ℝ ι) :
      (Matrix.wilkinsonMatrix A).toEuclideanLin v = (Matrix.perronVec A ⬝ᵥ v.ofLp) • y := by
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.wilkinsonMatrix_apply, PiLp.smul_apply, smul_eq_mul, y]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    change ‖(Matrix.wilkinsonMatrix A).toEuclideanLin v‖ ≤ 1 * ‖v‖
    rw [hmulVec v, norm_smul, hy_norm, mul_one, Real.norm_eq_abs, one_mul]
    have hinner : Matrix.perronVec A ⬝ᵥ v.ofLp = ⟪x, v⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    rw [hinner]
    simpa [hx_norm] using abs_real_inner_le_norm x v
  · have hvec : (Matrix.wilkinsonMatrix A).toEuclideanLin x = y := by
      rw [hmulVec x]
      have hxx : Matrix.perronVec A ⬝ᵥ x.ofLp = 1 := Matrix.perronVec_dotProduct_self hA
      rw [hxx, one_smul]
    have hbound : ‖(Matrix.wilkinsonMatrix A).toEuclideanLin x‖ ≤
        ‖Matrix.wilkinsonMatrix A‖ * ‖x‖ :=
      (Matrix.wilkinsonMatrix A).l2_opNorm_mulVec x
    rw [hvec, hy_norm, hx_norm, mul_one] at hbound
    exact hbound

/-- The structured Perron condition number never exceeds the unstructured one:
`κ^{struct}(ρ) ≤ κ(ρ)`. -/
theorem structPerronCond_le_perronCond (A : Matrix ι ι ℝ) (S : Set (ι × ι))
    [DecidablePred (· ∈ S)] :
    structPerronCond A S ≤ perronCond A := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [structPerronCond_def, perronCond_def, dotProduct]
  · by_cases hA : A.IsIrreducible
    · open scoped Matrix.Norms.Frobenius in
      have hproj : ‖Matrix.sparsityProj S (Matrix.wilkinsonMatrix A)‖ ≤ 1 := by
        have hle := Matrix.frobenius_norm_sparsityProj_le S (Matrix.wilkinsonMatrix A)
        rwa [frobenius_norm_wilkinsonMatrix_eq_one hA] at hle
      rw [structPerronCond_def, perronCond_def]
      exact div_le_div_of_nonneg_right hproj (Matrix.dotProduct_perronVec_transpose_pos hA).le
    · have h0 : Matrix.perronVec A = 0 := Matrix.perronVec_of_not_isIrreducible hA
      simp [structPerronCond_def, perronCond_def, h0]

/-- Identity `y ⬝ᵥ (E *ᵥ x) = ⟪wilkinsonMatrix A, E⟫_F` for the Frobenius inner product. -/
theorem dotProduct_mulVec_eq_frobenius_inner (A E : Matrix ι ι ℝ) :
    Matrix.perronVec Aᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec A) =
      open scoped Matrix.Norms.Frobenius in ⟪Matrix.wilkinsonMatrix A, E⟫_ℝ := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [dotProduct, Matrix.mulVec, Matrix.wilkinsonMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Unstructured Wilkinson sensitivity bound (Frobenius norm)**: for irreducible `A` and any
perturbation `E` with `‖E‖_F = 1`, `|y ⬝ᵥ (E *ᵥ x)| / (y ⬝ᵥ x) ≤ perronCond A`. -/
theorem abs_dotProduct_mulVec_div_le_perronCond_of_frobenius [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {E : Matrix ι ι ℝ}
    (hE : open scoped Matrix.Norms.Frobenius in ‖E‖ = 1) :
    |Matrix.perronVec Aᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec A)| /
        (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) ≤
      perronCond A := by
  open scoped Matrix.Norms.Frobenius in
  rw [dotProduct_mulVec_eq_frobenius_inner, perronCond_def]
  have hcs : |⟪Matrix.wilkinsonMatrix A, E⟫_ℝ| ≤ 1 := by
    calc |⟪Matrix.wilkinsonMatrix A, E⟫_ℝ|
        ≤ ‖Matrix.wilkinsonMatrix A‖ * ‖E‖ := abs_real_inner_le_norm _ _
      _ = 1 := by rw [frobenius_norm_wilkinsonMatrix_eq_one hA, hE, mul_one]
  exact div_le_div_of_nonneg_right hcs (Matrix.dotProduct_perronVec_transpose_pos hA).le

/-- **Unstructured Wilkinson sensitivity bound (Euclidean `ℓ²` operator norm)**: for irreducible `A`
and any perturbation `E` with `‖E‖_{2→2} = 1`, `|y ⬝ᵥ (E *ᵥ x)| / (y ⬝ᵥ x) ≤ perronCond A`. -/
theorem abs_dotProduct_mulVec_div_le_perronCond_of_l2_opNorm [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {E : Matrix ι ι ℝ}
    (hE : open scoped Matrix.Norms.L2Operator in ‖E‖ = 1) :
    |Matrix.perronVec Aᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec A)| /
        (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) ≤
      perronCond A := by
  open scoped Matrix.Norms.L2Operator in
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (Matrix.perronVec A)
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (Matrix.perronVec Aᵀ)
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [x, Real.norm_eq_abs, sq_abs, dotProduct, sq] using
        Matrix.perronVec_dotProduct_self hA
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg x])
  have hy_norm : ‖y‖ = 1 := by
    have hsq : ‖y‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [y, Real.norm_eq_abs, sq_abs, dotProduct, sq] using
        Matrix.perronVec_dotProduct_self hA.transpose
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg y])
  have hinner : Matrix.perronVec Aᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec A) =
      ⟪y, E.toEuclideanLin x⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [x, y, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm]
  have hcs : |Matrix.perronVec Aᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec A)| ≤ 1 := by
    rw [hinner]
    calc |⟪y, E.toEuclideanLin x⟫_ℝ|
        ≤ ‖y‖ * ‖E.toEuclideanLin x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖E‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (E.l2_opNorm_mulVec x) (norm_nonneg y)
      _ = 1 := by rw [hy_norm, hE, hx_norm, mul_one, mul_one]
  rw [perronCond_def]
  exact div_le_div_of_nonneg_right hcs (Matrix.dotProduct_perronVec_transpose_pos hA).le

/-- **Unstructured Wilkinson optimality**: the Wilkinson matrix `W = y xᵀ` attains the exact
unstructured sensitivity rate `perronCond A`. -/
theorem dotProduct_wilkinsonMatrix_mulVec_div_eq_perronCond [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) :
    (Matrix.perronVec Aᵀ ⬝ᵥ (Matrix.wilkinsonMatrix A *ᵥ Matrix.perronVec A)) /
        (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) =
      perronCond A := by
  have hnum : Matrix.perronVec Aᵀ ⬝ᵥ (Matrix.wilkinsonMatrix A *ᵥ Matrix.perronVec A) = 1 := by
    rw [dotProduct_mulVec_eq_frobenius_inner]
    open scoped Matrix.Norms.Frobenius in
    rw [real_inner_self_eq_norm_sq (Matrix.wilkinsonMatrix A),
      frobenius_norm_wilkinsonMatrix_eq_one hA, one_pow]
  rw [hnum, perronCond_def]

/-- **Unstructured Wilkinson right-sided Perron-root derivative**: perturbing `A` in the
Wilkinson direction `W = y xᵀ` achieves the exact right derivative `perronCond A` at `0`. -/
theorem hasDerivWithinAt_perronRoot_wilkinsonMatrix [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) :
    HasDerivWithinAt (fun t : ℝ ↦ Matrix.perronRoot (A + t • Matrix.wilkinsonMatrix A))
      (perronCond A) (Set.Ici 0) 0 := by
  have hnn : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ici 0),
      ∀ i j, 0 ≤ (A + t • Matrix.wilkinsonMatrix A) i j := by
    filter_upwards [self_mem_nhdsWithin] with t ht i j
    exact add_nonneg (hA.nonneg i j) (mul_nonneg ht (Matrix.wilkinsonMatrix_nonneg A i j))
  simpa only [dotProduct_wilkinsonMatrix_mulVec_div_eq_perronCond hA] using
    hA.hasDerivWithinAt_perronRoot hnn

/-- **Structured Wilkinson sensitivity bound**: for irreducible `A` and any perturbation
`E ∈ Matrix.sparsitySubmodule ℝ S` with `‖E‖_F = 1`,
`|y ⬝ᵥ (E *ᵥ x)| / (y ⬝ᵥ x) ≤ structPerronCond A S`. -/
theorem abs_dotProduct_mulVec_div_le_structPerronCond [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (S : Set (ι × ι)) [DecidablePred (· ∈ S)] {E : Matrix ι ι ℝ}
    (hES : E ∈ Matrix.sparsitySubmodule ℝ S)
    (hE : open scoped Matrix.Norms.Frobenius in ‖E‖ = 1) :
    |Matrix.perronVec Aᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec A)| /
        (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) ≤
      structPerronCond A S := by
  open scoped Matrix.Norms.Frobenius in
  have hsplit : Matrix.wilkinsonMatrix A =
      Matrix.sparsityProj S (Matrix.wilkinsonMatrix A) +
        Matrix.sparsityComplProj S (Matrix.wilkinsonMatrix A) :=
    (Matrix.sparsityProj_add_sparsityComplProj S (Matrix.wilkinsonMatrix A)).symm
  have horth : ⟪Matrix.sparsityComplProj S (Matrix.wilkinsonMatrix A), E⟫_ℝ = 0 := by
    rw [← Matrix.sparsityProj_eq_self_iff.mpr hES, real_inner_comm]
    exact Matrix.frobenius_inner_sparsityProj_sparsityComplProj S E (Matrix.wilkinsonMatrix A)
  have hinner : Matrix.perronVec Aᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec A) =
      ⟪Matrix.sparsityProj S (Matrix.wilkinsonMatrix A), E⟫_ℝ := by
    rw [dotProduct_mulVec_eq_frobenius_inner]
    conv_lhs => rw [hsplit]
    rw [inner_add_left, horth, add_zero]
  have hcs : |Matrix.perronVec Aᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec A)| ≤
      ‖Matrix.sparsityProj S (Matrix.wilkinsonMatrix A)‖ := by
    rw [hinner]
    calc |⟪Matrix.sparsityProj S (Matrix.wilkinsonMatrix A), E⟫_ℝ|
        ≤ ‖Matrix.sparsityProj S (Matrix.wilkinsonMatrix A)‖ * ‖E‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖Matrix.sparsityProj S (Matrix.wilkinsonMatrix A)‖ := by rw [hE, mul_one]
  rw [structPerronCond_def]
  exact div_le_div_of_nonneg_right hcs (Matrix.dotProduct_perronVec_transpose_pos hA).le

/-- **Structured Wilkinson optimality**: whenever `W_S := sparsityProj S (wilkinsonMatrix A) ≠ 0`,
the normalized structured Wilkinson perturbation `E := ‖W_S‖_F⁻¹ • W_S` is entrywise nonnegative,
belongs to `Matrix.sparsitySubmodule ℝ S`, has unit Frobenius norm, attains the structured
sensitivity ratio `structPerronCond A S`, and achieves the right-sided Perron-root derivative
`structPerronCond A S` at `0`. -/
theorem structWilkinsonPerturb_optimal [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    (S : Set (ι × ι)) [DecidablePred (· ∈ S)]
    (hproj : Matrix.sparsityProj S (Matrix.wilkinsonMatrix A) ≠ 0) :
    let W_S := Matrix.sparsityProj S (Matrix.wilkinsonMatrix A)
    let E := (open scoped Matrix.Norms.Frobenius in ‖W_S‖)⁻¹ • W_S
    (∀ i j, 0 ≤ E i j) ∧
    E ∈ Matrix.sparsitySubmodule ℝ S ∧
    (open scoped Matrix.Norms.Frobenius in ‖E‖ = 1) ∧
    (Matrix.perronVec Aᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec A)) /
        (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) = structPerronCond A S ∧
    HasDerivWithinAt (fun t : ℝ ↦ Matrix.perronRoot (A + t • E))
      (structPerronCond A S) (Set.Ici 0) 0 := by
  open scoped Matrix.Norms.Frobenius in
  intro W_S E
  have hnorm_pos : 0 < ‖W_S‖ := norm_pos_iff.mpr hproj
  have hE_nn : ∀ i j, 0 ≤ E i j := fun i j ↦
    mul_nonneg (inv_nonneg.mpr hnorm_pos.le)
      (sparsityProj_nonneg S (Matrix.wilkinsonMatrix_nonneg A) i j)
  have hE_mem : E ∈ Matrix.sparsitySubmodule ℝ S :=
    Submodule.smul_mem _ _ (Matrix.sparsityProj_mem_sparsitySubmodule S (Matrix.wilkinsonMatrix A))
  have hE_norm : ‖E‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hE_rate : (Matrix.perronVec Aᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec A)) /
      (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) = structPerronCond A S := by
    have hsplit : Matrix.wilkinsonMatrix A =
        W_S + Matrix.sparsityComplProj S (Matrix.wilkinsonMatrix A) :=
      (Matrix.sparsityProj_add_sparsityComplProj S (Matrix.wilkinsonMatrix A)).symm
    have horth : ⟪Matrix.sparsityComplProj S (Matrix.wilkinsonMatrix A), E⟫_ℝ = 0 := by
      rw [← Matrix.sparsityProj_eq_self_iff.mpr hE_mem, real_inner_comm]
      exact Matrix.frobenius_inner_sparsityProj_sparsityComplProj S E (Matrix.wilkinsonMatrix A)
    have hnum : Matrix.perronVec Aᵀ ⬝ᵥ (E *ᵥ Matrix.perronVec A) = ‖W_S‖ := by
      rw [dotProduct_mulVec_eq_frobenius_inner, hsplit, inner_add_left, horth, add_zero]
      dsimp only [E]
      rw [real_inner_comm, Matrix.frobenius_inner_smul_left, conj_trivial,
        real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul]
    rw [hnum, structPerronCond_def]
  have hE_deriv : HasDerivWithinAt (fun t : ℝ ↦ Matrix.perronRoot (A + t • E))
      (structPerronCond A S) (Set.Ici 0) 0 := by
    have hnn : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ici 0), ∀ i j, 0 ≤ (A + t • E) i j := by
      filter_upwards [self_mem_nhdsWithin] with t ht i j
      exact add_nonneg (hA.nonneg i j) (mul_nonneg ht (hE_nn i j))
    simpa only [hE_rate] using hA.hasDerivWithinAt_perronRoot hnn
  exact ⟨hE_nn, hE_mem, hE_norm, hE_rate, hE_deriv⟩

end PerronConditioning

/-! ### 2. Fréchet derivative of `expTail 1` and adjoint sensitivity identity -/

section ExpSensitivity

private noncomputable def transposeCLM {ι : Type*} :
    Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ where
  toLinearMap :=
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul }
  cont := by
    change Continuous (fun M : Matrix ι ι ℝ ↦ Matrix.of (fun i j ↦ M j i))
    exact continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply i).comp (continuous_apply j)

private lemma transpose_pow_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (n : ℕ) :
    (B ^ n)ᵀ = Bᵀ ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ', Matrix.transpose_mul, ih]

/-- For every real square matrix `B`, the Fréchet derivative of `exp_0 = expTail 1` at `B` is
`TauCeti.expFDeriv ℝ B`. -/
theorem hasFDerivAt_expTail_one {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    open scoped Matrix.Norms.L2Operator in
    HasFDerivAt (fun X : Matrix ι ι ℝ ↦ NormedSpace.expTail 1 X)
      (TauCeti.expFDeriv ℝ B) B := by
  open scoped Matrix.Norms.L2Operator in
  have hfun : (fun X : Matrix ι ι ℝ ↦ NormedSpace.expTail 1 X) =
      fun X ↦ NormedSpace.exp X - 1 := by
    ext X
    rw [NormedSpace.expTail_eq_sub_sum ℝ 1 X, Finset.range_one, Finset.sum_singleton]
    simp
  rw [hfun]
  exact (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) B).sub_const (1 : Matrix ι ι ℝ)

/-- Matrix transposition commutes with the matrix exponential: `exp (Bᵀ) = (exp B)ᵀ`. -/
theorem exp_transpose {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    NormedSpace.exp Bᵀ = (NormedSpace.exp B)ᵀ := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.l2OpNormedAlgebraReal
  have hsum : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • B ^ n) (NormedSpace.exp B) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) B)
  have hsumT : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • Bᵀ ^ n) (NormedSpace.exp B)ᵀ := by
    have hmap := hsum.map (transposeCLM (ι := ι)) (transposeCLM (ι := ι)).continuous
    refine hmap.congr_fun fun n ↦ ?_
    dsimp only [Function.comp_def, transposeCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [Matrix.transpose_smul, transpose_pow_eq]
  have hsumB : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • Bᵀ ^ n) (NormedSpace.exp Bᵀ) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) Bᵀ)
  exact hsumB.unique hsumT

/-- **Adjoint sensitivity identity for `exp_0` (`expTail 1`)**: the total sensitivity of
`exp_0(B)` to an entrywise perturbation `e_i e_jᵀ` equals the `(i, j)` entry of the Fréchet
derivative at `Bᵀ` in the all-ones direction `1 1ᵀ`. -/
theorem dotProduct_one_expFDeriv_single_mulVec_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (i j : ι) :
    open scoped Matrix.Norms.L2Operator in
    (fun _ ↦ (1 : ℝ)) ⬝ᵥ
        (TauCeti.expFDeriv ℝ B (Matrix.single i j (1 : ℝ)) *ᵥ (fun _ ↦ 1)) =
      (TauCeti.expFDeriv ℝ Bᵀ (Matrix.of fun _ _ ↦ (1 : ℝ))) i j := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.l2OpNormedAlgebraReal
  let ones : ι → ℝ := fun _ ↦ 1
  let J : Matrix ι ι ℝ := Matrix.of fun _ _ ↦ 1
  let E : Matrix ι ι ℝ := Matrix.single i j (1 : ℝ)
  let phi : Matrix ι ι ℝ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun M ↦ ones ⬝ᵥ (M *ᵥ ones)
          map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
          map_smul' := fun c M ↦ by
            rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] }
      cont := by
        change Continuous (fun M : Matrix ι ι ℝ ↦ ∑ a : ι, 1 * ∑ b : ι, M a b * 1)
        fun_prop }
  let psi : Matrix ι ι ℝ →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun M ↦ M i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := continuous_id.matrix_elem i j }
  have hintL : IntervalIntegrable
      (fun t : ℝ ↦ NormedSpace.exp ((1 - t) • B) * E * NormedSpace.exp (t • B))
      MeasureTheory.volume 0 1 :=
    TauCeti.intervalIntegrable_exp_smul_mul_mul_exp_smul B E B
  have hintR : IntervalIntegrable
      (fun t : ℝ ↦ NormedSpace.exp ((1 - t) • Bᵀ) * J * NormedSpace.exp (t • Bᵀ))
      MeasureTheory.volume 0 1 :=
    TauCeti.intervalIntegrable_exp_smul_mul_mul_exp_smul Bᵀ J Bᵀ
  have hevalL := phi.intervalIntegral_comp_comm hintL
  have hevalR := psi.intervalIntegral_comp_comm hintR
  have hL : ones ⬝ᵥ (TauCeti.expFDeriv ℝ B E *ᵥ ones) =
      ∫ t in (0 : ℝ)..1,
        phi (NormedSpace.exp ((1 - t) • B) * E * NormedSpace.exp (t • B)) := by
    rw [TauCeti.expFDeriv_apply_eq_integral]
    exact hevalL.symm
  have hR : (TauCeti.expFDeriv ℝ Bᵀ J) i j =
      ∫ t in (0 : ℝ)..1,
        psi (NormedSpace.exp ((1 - t) • Bᵀ) * J * NormedSpace.exp (t • Bᵀ)) := by
    rw [TauCeti.expFDeriv_apply_eq_integral]
    exact hevalR.symm
  rw [hL, hR]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  let X := NormedSpace.exp ((1 - t) • B)
  let Y := NormedSpace.exp (t • B)
  have hX : NormedSpace.exp ((1 - t) • Bᵀ) = Xᵀ := by
    rw [← Matrix.transpose_smul, exp_transpose]
  have hY : NormedSpace.exp (t • Bᵀ) = Yᵀ := by
    rw [← Matrix.transpose_smul, exp_transpose]
  change ones ⬝ᵥ ((X * E * Y) *ᵥ ones) = (NormedSpace.exp ((1 - t) • Bᵀ) * J *
    NormedSpace.exp (t • Bᵀ)) i j
  rw [hX, hY]
  have hLHS : ones ⬝ᵥ ((X * E * Y) *ᵥ ones) = (∑ a : ι, X a i) * (∑ b : ι, Y j b) := by
    simp only [ones, dotProduct, Matrix.mulVec, Matrix.mul_apply, E, Matrix.single_apply,
      one_mul, mul_one]
    have hterm (a b : ι) : (∑ k : ι, (∑ l : ι, X a l * (if i = l ∧ j = k then (1 : ℝ) else 0)) *
        Y k b) = X a i * Y j b := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hli; simp [hli.symm]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · intro k _ hkj
        simp [hkj.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    calc ∑ a : ι, ∑ b : ι,
          ∑ k : ι, (∑ l : ι, X a l * (if i = l ∧ j = k then (1 : ℝ) else 0)) * Y k b
        = ∑ a : ι, ∑ b : ι, X a i * Y j b :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hterm a b
      _ = ∑ a : ι, X a i * ∑ b : ι, Y j b :=
          Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum Finset.univ (fun b ↦ Y j b) (X a i)).symm
      _ = (∑ a : ι, X a i) * ∑ b : ι, Y j b :=
          (Finset.sum_mul Finset.univ (fun a ↦ X a i) (∑ b : ι, Y j b)).symm
  have hRHS : (Xᵀ * J * Yᵀ) i j = (∑ a : ι, X a i) * (∑ b : ι, Y j b) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, J, Matrix.of_apply, mul_one]
    exact (Finset.mul_sum Finset.univ (fun k ↦ Y j k) (∑ l : ι, X l i)).symm
  rw [hLHS, hRHS]

end ExpSensitivity

end Papers.arxiv_2409_05575

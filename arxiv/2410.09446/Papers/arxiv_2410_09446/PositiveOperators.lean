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

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Positive Operators, Iterated Square Roots, and Operator Decompositions

Bounded Hilbert-space operator preliminaries and structural decompositions on a complex Hilbert
space `H` (`H →L[ℂ] H`) inside `Papers.arxiv_2410_09446` used to construct and characterize
matrix-valued Riesz bases over locally compact abelian groups:

1. Existence, uniqueness, polynomial approximation, invertibility, and operator-norm identities
   for the positive square root `CFC.sqrt T` of a positive operator `T`.
2. Invertibility of `1 + S` and finite geometric sums `∑ j ∈ Finset.range (n + 1), T ^ j`,
   commutativity-preserving positivity of products, and positivity of powers.
3. Unitary polar decomposition of bijective bounded operators and iterated dyadic square roots
   `iteratedSqrt` together with their norms and inverses.
4. Preservation of invertibility under Loewner dominance `0 ≤ P₁ ≤ P₂`.
5. Existence, explicit formula, orthogonality, and uniqueness of the Jordan decomposition
   `T = jordanPosPart T - jordanNegPart T` of a self-adjoint operator.
6. Unitary decompositions of contractions and nonzero self-adjoint operators, together with the
   Cartesian decomposition of arbitrary bounded operators into self-adjoint components.

## Main declarations

* `isPositive_cfcSqrt`, `cfcSqrt_mul_self`, `cfcSqrt_comp_self`, `cfcSqrt_sq`,
  `eq_cfcSqrt_of_isPositive_sq_eq`, `existsUnique_isPositive_sq_eq`: unique positive square root of
  a positive bounded operator.
* `exists_real_polynomial_tendsto_cfcSqrt`, `exists_polynomial_tendsto_cfcSqrt`,
  `exists_polynomial_tendsto_cfcSqrt_apply`: uniform and strong operator convergence of
  polynomials in `T` to `CFC.sqrt T`.
* `isUnit_cfcSqrt_iff`, `isUnit_cfcSqrt_of_isUnit`, `bijective_cfcSqrt_iff`,
  `bijective_cfcSqrt_of_bijective`, `norm_cfcSqrt_eq_sqrt`, `norm_cfcSqrt_eq_rpow_half`:
  invertibility, bijectivity, and norm of `CFC.sqrt T`.
* `isUnit_one_add_of_isPositive`, `bijective_one_add_of_isPositive`,
  `isPositive_mul_of_commute`, `isPositive_pow`, `isUnit_geom_sum_of_isPositive`,
  `bijective_geom_sum_of_isPositive`: algebraic closure and invertibility properties of positive
  operators.
* `isPositive_adjoint_mul_self`, `bijective_adjoint_mul_self`,
  `bijective_cfcSqrt_adjoint_mul_self`, `comp_symm_ofBijective_cfcSqrt_mem_unitary`,
  `bijective_comp_symm_ofBijective_cfcSqrt`, `eq_comp_symm_ofBijective_comp_cfcSqrt`: unitary
  polar decomposition of a bijective bounded operator.
* `iteratedSqrt`, `iteratedSqrt_def`, `iteratedSqrt_zero`, `iteratedSqrt_succ`,
  `isPositive_iteratedSqrt`, `isUnit_iteratedSqrt_iff`, `bijective_iteratedSqrt_iff`,
  `norm_iteratedSqrt`, `isPositive_symm_of_isPositive`,
  `iteratedSqrt_mul_iteratedSqrt_symm`, `iteratedSqrt_symm_mul_iteratedSqrt`,
  `symm_ofBijective_iteratedSqrt`, `coe_symm_ofBijective_iteratedSqrt`,
  `norm_coe_symm_ofBijective_iteratedSqrt`: iterated dyadic square roots `T^{1/2^n}`, their norms,
  and compatibility with operator inversion.
* `isPositive_norm_smul_one_sub`, `isUnit_of_isPositive_sub_of_isUnit`,
  `bijective_of_isPositive_sub_of_bijective`: invertibility transfer under Loewner order
  dominance.
* `jordanPosPart`, `jordanPosPart_def`, `jordanNegPart`, `jordanNegPart_def`,
  `jordanPosPart_zero`, `jordanNegPart_zero`, `isPositive_sq_of_isSelfAdjoint`,
  `jordanPosPart_eq_posPart`, `jordanNegPart_eq_negPart`, `isPositive_jordanPosPart`,
  `isPositive_jordanNegPart`, `jordanPosPart_sub_jordanNegPart`,
  `eq_jordanPosPart_sub_jordanNegPart`, `jordanPosPart_mul_jordanNegPart`,
  `eq_jordanPosPart_and_eq_jordanNegPart`, `existsUnique_jordan_decomposition`,
  `bijective_one_add_jordanPosPart`, `bijective_one_add_jordanNegPart`: orthogonal
  positive-negative Jordan decomposition of self-adjoint operators.
* `isPositive_one_sub_sq`, `add_I_smul_cfcSqrt_one_sub_sq_mem_unitary`,
  `sub_I_smul_cfcSqrt_one_sub_sq_mem_unitary`, `bijective_add_I_smul_cfcSqrt_one_sub_sq`,
  `bijective_sub_I_smul_cfcSqrt_one_sub_sq`, `eq_half_smul_add_sub_I_smul_cfcSqrt_one_sub_sq`,
  `isPositive_norm_sq_smul_one_sub_sq`, `inv_norm_smul_add_I_smul_cfcSqrt_mem_unitary`,
  `inv_norm_smul_sub_I_smul_cfcSqrt_mem_unitary`, `bijective_inv_norm_smul_add_I_smul_cfcSqrt`,
  `bijective_inv_norm_smul_sub_I_smul_cfcSqrt`, `isSelfAdjoint_add_adjoint`,
  `isSelfAdjoint_neg_I_smul_sub_adjoint`, `neg_I_smul_sub_adjoint_sq`,
  `eq_cartesian_decomposition`, `isPositive_norm_sq_smul_one_add_sub_adjoint_sq`,
  `neg_I_div_norm_smul_sub_cfcSqrt_mem_unitary`, `neg_I_div_norm_smul_add_cfcSqrt_mem_unitary`,
  `bijective_neg_I_div_norm_smul_sub_cfcSqrt`, `bijective_neg_I_div_norm_smul_add_cfcSqrt`:
  unitary and Cartesian decompositions of bounded operators.

## Source correspondence

* Section 2.1 (`main.tex`, lines 78–95):
  * `\label{thpo}`: `isPositive_cfcSqrt`, `cfcSqrt_sq`, `cfcSqrt_mul_self`, `cfcSqrt_comp_self`,
    `eq_cfcSqrt_of_isPositive_sq_eq`, `existsUnique_isPositive_sq_eq`,
    `exists_real_polynomial_tendsto_cfcSqrt`, `exists_polynomial_tendsto_cfcSqrt`,
    `exists_polynomial_tendsto_cfcSqrt_apply`, `isUnit_cfcSqrt_of_isUnit`, `isUnit_cfcSqrt_iff`,
    `bijective_cfcSqrt_of_bijective`, `bijective_cfcSqrt_iff`.
  * `\label{remsq}`: `norm_cfcSqrt_eq_sqrt`, `norm_cfcSqrt_eq_rpow_half`.
  * `\label{lem1a}` (and `\label{cose}`): `isUnit_one_add_of_isPositive`,
    `bijective_one_add_of_isPositive`, `ContinuousLinearMap.IsPositive.add`,
    `isPositive_mul_of_commute`, `isPositive_pow`, `isUnit_geom_sum_of_isPositive`,
    `bijective_geom_sum_of_isPositive`.
* Section 3 (`main.tex`, lines 374–400, 408–410, 419–424, 433–458):
  * Polar decomposition and iterated dyadic powers (`\label{thmpol}`, and the
    norm/inverse remark on lines 388–400): `isPositive_adjoint_mul_self`,
    `bijective_adjoint_mul_self`, `bijective_cfcSqrt_adjoint_mul_self`,
    `comp_symm_ofBijective_cfcSqrt_mem_unitary`, `bijective_comp_symm_ofBijective_cfcSqrt`,
    `eq_comp_symm_ofBijective_comp_cfcSqrt`, `iteratedSqrt`, `isPositive_iteratedSqrt`,
    `bijective_iteratedSqrt_iff`, `norm_iteratedSqrt`, `isPositive_symm_of_isPositive`,
    `symm_ofBijective_iteratedSqrt`, `coe_symm_ofBijective_iteratedSqrt`,
    `norm_coe_symm_ofBijective_iteratedSqrt`.
  * `\label{2ps}` (lines 403–410): `isPositive_norm_smul_one_sub`,
    `isUnit_of_isPositive_sub_of_isUnit`, `bijective_of_isPositive_sub_of_bijective`.
  * `\label{propp}` (and `\label{thmmisc24}`, lines 419–432): `jordanPosPart`, `jordanNegPart`,
    `isPositive_sq_of_isSelfAdjoint`, `isPositive_jordanPosPart`, `isPositive_jordanNegPart`,
    `eq_jordanPosPart_sub_jordanNegPart`, `jordanPosPart_mul_jordanNegPart`,
    `eq_jordanPosPart_and_eq_jordanNegPart`, `existsUnique_jordan_decomposition`,
    `bijective_one_add_jordanPosPart`, `bijective_one_add_jordanNegPart`.
  * `\label{eqsa}` and `\label{eqsa2}` (and `\label{thsa2}`, lines 433–458):
    `isPositive_one_sub_sq`, `add_I_smul_cfcSqrt_one_sub_sq_mem_unitary`,
    `sub_I_smul_cfcSqrt_one_sub_sq_mem_unitary`,
    `eq_half_smul_add_sub_I_smul_cfcSqrt_one_sub_sq`, `isPositive_norm_sq_smul_one_sub_sq`,
    `inv_norm_smul_add_I_smul_cfcSqrt_mem_unitary`,
    `inv_norm_smul_sub_I_smul_cfcSqrt_mem_unitary`, `isSelfAdjoint_add_adjoint`,
    `isSelfAdjoint_neg_I_smul_sub_adjoint`, `neg_I_smul_sub_adjoint_sq`,
    `eq_cartesian_decomposition`, `neg_I_div_norm_smul_sub_cfcSqrt_mem_unitary`,
    `neg_I_div_norm_smul_add_cfcSqrt_mem_unitary`.

## Formalization Notes

* Formalization notes on division by operator norms: in `\label{thsa2}` and `\label{clarefii}`
  (`main.tex`, lines 439–459), rescaling by `1 / ‖T‖`, `1 / ‖T + T*‖`, and `-i / ‖T - T*‖`
  implicitly requires `T ≠ 0`, `T + T† ≠ 0`, and `T - T† ≠ 0`, respectively; these nonvanishing
  hypotheses are stated explicitly in the rescaled unitary theorems below.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2410_09446

open ContinuousLinearMap
open scoped InnerProduct NNReal

section Precomplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If a continuous linear equivalence `e : H ≃L[ℂ] H` is positive as a bounded operator, then its
inverse `e.symm` is also positive. -/
theorem isPositive_symm_of_isPositive {e : H ≃L[ℂ] H} (hT : (e : H →L[ℂ] H).IsPositive) :
    (e.symm : H →L[ℂ] H).IsPositive :=
  (isPositive_toLinearMap_iff _).mp
    (LinearMap.IsPositive.toLinearMap_symm (T := e.toLinearEquiv)
      ((isPositive_toLinearMap_iff _).mpr hT))

end Precomplete

section Complete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isUnit_of_mem_unitary {W : H →L[ℂ] H} (hW : W ∈ unitary (H →L[ℂ] H)) :
    IsUnit W :=
  ⟨⟨W, star W, (Unitary.mem_iff.mp hW).2, (Unitary.mem_iff.mp hW).1⟩, rfl⟩

/-! ### Positive Square Roots, Polynomial Approximation, and Norms -/

/-- The continuous-functional-calculus square root `CFC.sqrt T` of a positive bounded operator `T`
on a complex Hilbert space is positive. -/
theorem isPositive_cfcSqrt {T : H →L[ℂ] H} (hT : T.IsPositive) : (CFC.sqrt T).IsPositive := by
  rw [← nonneg_iff_isPositive, CFC.sqrt_eq_real_sqrt T (nonneg_iff_isPositive.mpr hT)]
  exact cfcₙ_nonneg fun x _ ↦ Real.sqrt_nonneg x

/-- Multiplying `CFC.sqrt T` by itself recovers a positive bounded operator `T`. -/
theorem cfcSqrt_mul_self {T : H →L[ℂ] H} (hT : T.IsPositive) :
    CFC.sqrt T * CFC.sqrt T = T :=
  CFC.sqrt_mul_sqrt_self T (nonneg_iff_isPositive.mpr hT)

/-- Composing `CFC.sqrt T` with itself recovers a positive bounded operator `T`. -/
theorem cfcSqrt_comp_self {T : H →L[ℂ] H} (hT : T.IsPositive) :
    CFC.sqrt T ∘L CFC.sqrt T = T :=
  cfcSqrt_mul_self hT

/-- The square of `CFC.sqrt T` equals `T` for every positive bounded operator `T`. -/
theorem cfcSqrt_sq {T : H →L[ℂ] H} (hT : T.IsPositive) :
    CFC.sqrt T ^ 2 = T :=
  CFC.sq_sqrt T (nonneg_iff_isPositive.mpr hT)

/-- Any positive bounded operator `W` satisfying `W ^ 2 = T` for a positive operator `T` coincides
with `CFC.sqrt T`. -/
theorem eq_cfcSqrt_of_isPositive_sq_eq {T : H →L[ℂ] H} (hT : T.IsPositive) {W : H →L[ℂ] H}
    (hW : W.IsPositive) (hW2 : W ^ 2 = T) : W = CFC.sqrt T :=
  (CFC.sq_eq_sq_iff W (CFC.sqrt T) (nonneg_iff_isPositive.mpr hW) (CFC.sqrt_nonneg T)).mp
    (hW2.trans (cfcSqrt_sq hT).symm)

/-- Every positive bounded operator `T` on a complex Hilbert space admits a unique positive bounded
operator `W` satisfying `W ^ 2 = T`. -/
theorem existsUnique_isPositive_sq_eq {T : H →L[ℂ] H} (hT : T.IsPositive) :
    ∃! W : H →L[ℂ] H, W.IsPositive ∧ W ^ 2 = T :=
  ⟨CFC.sqrt T, ⟨isPositive_cfcSqrt hT, cfcSqrt_sq hT⟩,
    fun _ ⟨hW, hW2⟩ ↦ eq_cfcSqrt_of_isPositive_sq_eq hT hW hW2⟩

/-- For a positive bounded operator `T`, `CFC.sqrt T` is the operator-norm limit of a sequence of
real polynomials evaluated at `T`. -/
theorem exists_real_polynomial_tendsto_cfcSqrt {T : H →L[ℂ] H} (hT : T.IsPositive) :
    ∃ p : ℕ → Polynomial ℝ,
      Filter.Tendsto (fun k ↦ Polynomial.aeval T (p k)) Filter.atTop (nhds (CFC.sqrt T)) := by
  have hT0 : 0 ≤ T := nonneg_iff_isPositive.mpr hT
  have hTsa : IsSelfAdjoint T := hT.isSelfAdjoint
  have hex : ∀ k : ℕ, ∃ q : Polynomial ℝ,
      ∀ x ∈ Set.Icc 0 ‖T‖, |q.eval x - Real.sqrt x| < 1 / ((k : ℝ) + 1) :=
    fun k ↦ exists_polynomial_near_of_continuousOn 0 ‖T‖ Real.sqrt
      Real.continuous_sqrt.continuousOn (1 / ((k : ℝ) + 1)) (by positivity)
  choose p hp using hex
  refine ⟨p, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  rw [Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm]
  have heq : Polynomial.aeval T (p k) - CFC.sqrt T =
      cfc (fun x : ℝ ↦ (p k).eval x - Real.sqrt x) T := by
    rw [← cfc_polynomial (p k) T hTsa, CFC.sqrt_eq_real_sqrt T hT0, cfcₙ_eq_cfc,
      ← cfc_sub (p k).eval Real.sqrt T (p k).continuous.continuousOn
        Real.continuous_sqrt.continuousOn]
  have hbound : ‖Polynomial.aeval T (p k) - CFC.sqrt T‖ ≤ 1 / ((k : ℝ) + 1) := by
    rw [heq]
    refine norm_cfc_le (by positivity) fun x hx ↦ ?_
    have hx0 : 0 ≤ x :=
      quasispectrum_nonneg_of_nonneg T hT0 x (spectrum_subset_quasispectrum ℝ T hx)
    have hx1 : x ≤ ‖T‖ :=
      (Real.le_norm_self x).trans (IsometricContinuousFunctionalCalculus.norm_spectrum_le T hx hTsa)
    rw [Real.norm_eq_abs]
    exact (hp k x ⟨hx0, hx1⟩).le
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hlt : 1 / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hk_pos]
    have hN' : 1 < ε * (N : ℝ) := (div_lt_iff₀' hε).mp hN
    have hNk : (N : ℝ) < (k : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hk
    nlinarith
  exact hbound.trans_lt hlt

/-- For a positive bounded operator `T`, `CFC.sqrt T` is the operator-norm limit of a sequence of
complex polynomials evaluated at `T`. -/
theorem exists_polynomial_tendsto_cfcSqrt {T : H →L[ℂ] H} (hT : T.IsPositive) :
    ∃ p : ℕ → Polynomial ℂ,
      Filter.Tendsto (fun k ↦ Polynomial.aeval T (p k)) Filter.atTop (nhds (CFC.sqrt T)) := by
  obtain ⟨p, hp⟩ := exists_real_polynomial_tendsto_cfcSqrt hT
  refine ⟨fun k ↦ (p k).map (algebraMap ℝ ℂ), ?_⟩
  simpa only [Polynomial.aeval_map_algebraMap] using hp

/-- For a positive bounded operator `T`, there exists a sequence of complex polynomials in `T`
converging strongly (pointwise on every `x : H`) to `CFC.sqrt T`. -/
theorem exists_polynomial_tendsto_cfcSqrt_apply {T : H →L[ℂ] H} (hT : T.IsPositive) :
    ∃ p : ℕ → Polynomial ℂ, ∀ x : H,
      Filter.Tendsto (fun k ↦ Polynomial.aeval T (p k) x) Filter.atTop (nhds (CFC.sqrt T x)) := by
  obtain ⟨p, hp⟩ := exists_polynomial_tendsto_cfcSqrt hT
  exact ⟨p, fun x ↦ ((ContinuousLinearMap.apply ℂ H x).continuous.tendsto _).comp hp⟩

/-- For a positive bounded operator `T`, `CFC.sqrt T` is a unit if and only if `T` is a unit. -/
theorem isUnit_cfcSqrt_iff {T : H →L[ℂ] H} (hT : T.IsPositive) :
    IsUnit (CFC.sqrt T) ↔ IsUnit T :=
  CFC.isUnit_sqrt_iff T (nonneg_iff_isPositive.mpr hT)

/-- If a positive bounded operator `T` is invertible, then `CFC.sqrt T` is invertible. -/
theorem isUnit_cfcSqrt_of_isUnit {T : H →L[ℂ] H} (hT : T.IsPositive) (hU : IsUnit T) :
    IsUnit (CFC.sqrt T) :=
  (isUnit_cfcSqrt_iff hT).mpr hU

/-- For a positive bounded operator `T`, `CFC.sqrt T` is bijective if and only if `T` is
bijective. -/
theorem bijective_cfcSqrt_iff {T : H →L[ℂ] H} (hT : T.IsPositive) :
    Function.Bijective (CFC.sqrt T : H →L[ℂ] H) ↔ Function.Bijective T := by
  rw [← isUnit_iff_bijective, ← isUnit_iff_bijective, isUnit_cfcSqrt_iff hT]

/-- If a positive bounded operator `T` is bijective, then `CFC.sqrt T` is bijective. -/
theorem bijective_cfcSqrt_of_bijective {T : H →L[ℂ] H} (hT : T.IsPositive)
    (hB : Function.Bijective T) : Function.Bijective (CFC.sqrt T : H →L[ℂ] H) :=
  (bijective_cfcSqrt_iff hT).mpr hB

/-- The operator norm of `CFC.sqrt T` for a positive operator `T` equals `√‖T‖`. -/
theorem norm_cfcSqrt_eq_sqrt {T : H →L[ℂ] H} (hT : T.IsPositive) :
    ‖CFC.sqrt T‖ = Real.sqrt ‖T‖ :=
  CFC.norm_sqrt T (nonneg_iff_isPositive.mpr hT)

/-- The operator norm of `CFC.sqrt T` for a positive operator `T` equals `‖T‖ ^ (1 / 2 : ℝ)`. -/
theorem norm_cfcSqrt_eq_rpow_half {T : H →L[ℂ] H} (hT : T.IsPositive) :
    ‖CFC.sqrt T‖ = ‖T‖ ^ (1 / 2 : ℝ) := by
  rw [norm_cfcSqrt_eq_sqrt hT, Real.sqrt_eq_rpow]

/-! ### Algebraic Properties and Invertibility of Positive Perturbations -/

/-- For any positive bounded operator `S` on a complex Hilbert space, `1 + S` is a unit. -/
theorem isUnit_one_add_of_isPositive {S : H →L[ℂ] H} (hS : S.IsPositive) : IsUnit (1 + S) :=
  hS.isUnit_one_add

/-- For any positive bounded operator `S` on a complex Hilbert space, `1 + S` is bijective. -/
theorem bijective_one_add_of_isPositive {S : H →L[ℂ] H} (hS : S.IsPositive) :
    Function.Bijective (1 + S : H →L[ℂ] H) :=
  isUnit_iff_bijective.mp (isUnit_one_add_of_isPositive hS)

/-- The product of two commuting positive bounded operators on a complex Hilbert space is
positive. -/
theorem isPositive_mul_of_commute {T S : H →L[ℂ] H} (hT : T.IsPositive) (hS : S.IsPositive)
    (hcomm : T * S = S * T) : (T * S).IsPositive := by
  have hcomm_sqrt : Commute (CFC.sqrt T) S :=
    Commute.cfcₙ_nnreal (show Commute T S from hcomm) NNReal.sqrt
  have hfactor : T * S = (CFC.sqrt T)† ∘L S ∘L CFC.sqrt T := by
    rw [(isPositive_cfcSqrt hT).isSelfAdjoint.adjoint_eq, ← mul_def, ← mul_def,
      ← hcomm_sqrt.eq, ← mul_assoc, cfcSqrt_mul_self hT]
  rw [hfactor]
  exact hS.adjoint_conj (CFC.sqrt T)

/-- Every natural-number power of a positive bounded operator is positive. -/
theorem isPositive_pow {T : H →L[ℂ] H} (hT : T.IsPositive) (n : ℕ) : (T ^ n).IsPositive := by
  induction n with
  | zero => simpa only [pow_zero] using isPositive_one
  | succ k ih =>
    rw [pow_succ]
    exact isPositive_mul_of_commute ih hT ((Commute.refl T).pow_left k)

/-- For a positive bounded operator `T` and any `n : ℕ`, the partial geometric sum
`∑ j ∈ Finset.range (n + 1), T ^ j` is a unit. -/
theorem isUnit_geom_sum_of_isPositive {T : H →L[ℂ] H} (hT : T.IsPositive) (n : ℕ) :
    IsUnit (∑ j ∈ Finset.range (n + 1), T ^ j) := by
  rw [Finset.sum_range_succ', pow_zero, add_comm]
  exact isUnit_one_add_of_isPositive (isPositive_sum _ fun j _ ↦ isPositive_pow hT (j + 1))

/-- For a positive bounded operator `T` and any `n : ℕ`, the partial geometric sum
`∑ j ∈ Finset.range (n + 1), T ^ j` is bijective. -/
theorem bijective_geom_sum_of_isPositive {T : H →L[ℂ] H} (hT : T.IsPositive) (n : ℕ) :
    Function.Bijective (∑ j ∈ Finset.range (n + 1), T ^ j : H →L[ℂ] H) :=
  isUnit_iff_bijective.mp (isUnit_geom_sum_of_isPositive hT n)

/-! ### Bijective Polar Decomposition and Iterated Dyadic Square Roots -/

/-- For any bounded operator `U : H →L[ℂ] H`, the Gram operator `U† * U` is positive. -/
theorem isPositive_adjoint_mul_self (U : H →L[ℂ] H) : (U† * U).IsPositive :=
  isPositive_adjoint_comp_self U

/-- If `U : H →L[ℂ] H` is bijective, then `U† * U` is bijective. -/
theorem bijective_adjoint_mul_self {U : H →L[ℂ] H} (hU : Function.Bijective U) :
    Function.Bijective (U† * U : H →L[ℂ] H) := by
  have hUnit : IsUnit U := isUnit_iff_bijective.mpr hU
  exact isUnit_iff_bijective.mp ((star_eq_adjoint U ▸ hUnit.star).mul hUnit)

/-- If `U : H →L[ℂ] H` is bijective, then its modulus `CFC.sqrt (U† * U)` is bijective. -/
theorem bijective_cfcSqrt_adjoint_mul_self {U : H →L[ℂ] H} (hU : Function.Bijective U) :
    Function.Bijective (CFC.sqrt (U† * U) : H →L[ℂ] H) :=
  bijective_cfcSqrt_of_bijective (isPositive_adjoint_mul_self U) (bijective_adjoint_mul_self hU)

/-- For a bijective bounded operator `U : H →L[ℂ] H`, the polar factor
`W = U ∘L (eP.symm : H →L[ℂ] H)` obtained from `eP = ContinuousLinearEquiv.ofBijective` of
`CFC.sqrt (U† * U)` is unitary. -/
theorem comp_symm_ofBijective_cfcSqrt_mem_unitary {U : H →L[ℂ] H} (hU : Function.Bijective U) :
    let eP := ContinuousLinearEquiv.ofBijective (CFC.sqrt (U† * U))
      (LinearMap.ker_eq_bot.mpr (bijective_cfcSqrt_adjoint_mul_self hU).1)
      (LinearMap.range_eq_top.mpr (bijective_cfcSqrt_adjoint_mul_self hU).2)
    U ∘L (eP.symm : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) := by
  intro eP
  set P := CFC.sqrt (U† * U)
  have hPsa : IsSelfAdjoint P := (isPositive_cfcSqrt (isPositive_adjoint_mul_self U)).isSelfAdjoint
  have hP_right : P * (eP.symm : H →L[ℂ] H) = 1 := by
    ext x
    exact eP.apply_symm_apply x
  have hP_left : (eP.symm : H →L[ℂ] H) * P = 1 := by
    ext x
    exact eP.symm_apply_apply x
  have hsymm_sa : star (eP.symm : H →L[ℂ] H) = (eP.symm : H →L[ℂ] H) := by
    calc star (eP.symm : H →L[ℂ] H)
        = star (eP.symm : H →L[ℂ] H) * (P * (eP.symm : H →L[ℂ] H)) := by rw [hP_right, mul_one]
      _ = (star (eP.symm : H →L[ℂ] H) * star P) * (eP.symm : H →L[ℂ] H) := by
          rw [hPsa.star_eq, mul_assoc]
      _ = star (P * (eP.symm : H →L[ℂ] H)) * (eP.symm : H →L[ℂ] H) := by rw [star_mul]
      _ = (eP.symm : H →L[ℂ] H) := by rw [hP_right, star_one, one_mul]
  set W := U ∘L (eP.symm : H →L[ℂ] H)
  have hstarW_W : star W * W = 1 := by
    calc star W * W
        = star (eP.symm : H →L[ℂ] H) * (star U * U) * (eP.symm : H →L[ℂ] H) := by
            simp only [W, ← mul_def, star_mul, mul_assoc]
      _ = (eP.symm : H →L[ℂ] H) * (P * P) * (eP.symm : H →L[ℂ] H) := by
            rw [hsymm_sa, star_eq_adjoint, cfcSqrt_mul_self (isPositive_adjoint_mul_self U)]
      _ = ((eP.symm : H →L[ℂ] H) * P) * (P * (eP.symm : H →L[ℂ] H)) := by
            simp only [mul_assoc]
      _ = 1 := by rw [hP_left, hP_right, mul_one]
  have hW_unit : IsUnit W := isUnit_iff_bijective.mpr (hU.comp eP.symm.bijective)
  have hW_starW : W * star W = 1 :=
    hW_unit.mul_right_cancel (by rw [mul_assoc, hstarW_W, mul_one, one_mul])
  exact Unitary.mem_iff.mpr ⟨hstarW_W, hW_starW⟩

/-- For a bijective bounded operator `U : H →L[ℂ] H`, the polar unitary factor
`U ∘L (eP.symm : H →L[ℂ] H)` is bijective. -/
theorem bijective_comp_symm_ofBijective_cfcSqrt {U : H →L[ℂ] H} (hU : Function.Bijective U) :
    let eP := ContinuousLinearEquiv.ofBijective (CFC.sqrt (U† * U))
      (LinearMap.ker_eq_bot.mpr (bijective_cfcSqrt_adjoint_mul_self hU).1)
      (LinearMap.range_eq_top.mpr (bijective_cfcSqrt_adjoint_mul_self hU).2)
    Function.Bijective (U ∘L (eP.symm : H →L[ℂ] H) : H →L[ℂ] H) := by
  intro eP
  exact isUnit_iff_bijective.mp
    (isUnit_of_mem_unitary (comp_symm_ofBijective_cfcSqrt_mem_unitary hU))

/-- Polar factorization `U = W ∘L CFC.sqrt (U† * U)` of a bijective bounded operator `U`, where
`W = U ∘L (eP.symm : H →L[ℂ] H)`. -/
theorem eq_comp_symm_ofBijective_comp_cfcSqrt {U : H →L[ℂ] H} (hU : Function.Bijective U) :
    let eP := ContinuousLinearEquiv.ofBijective (CFC.sqrt (U† * U))
      (LinearMap.ker_eq_bot.mpr (bijective_cfcSqrt_adjoint_mul_self hU).1)
      (LinearMap.range_eq_top.mpr (bijective_cfcSqrt_adjoint_mul_self hU).2)
    U = (U ∘L (eP.symm : H →L[ℂ] H)) ∘L CFC.sqrt (U† * U) := by
  intro eP
  ext x
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [ContinuousLinearEquiv.ofBijective_symm_apply_apply]

/-- The `n`-fold iterated continuous-functional-calculus square root `T^{1/2^n}` of a bounded
operator `T : H →L[ℂ] H`. -/
def iteratedSqrt (n : ℕ) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  CFC.sqrt^[n] T

/-- Definitional equation for `ContinuousLinearMap.iteratedSqrt`. -/
theorem iteratedSqrt_def (n : ℕ) (T : H →L[ℂ] H) :
    iteratedSqrt n T = CFC.sqrt^[n] T := rfl

/-- Zero iterations of `CFC.sqrt` leave `T` unchanged. -/
@[simp, grind =]
theorem iteratedSqrt_zero (T : H →L[ℂ] H) : iteratedSqrt 0 T = T := rfl

/-- One additional step of `iteratedSqrt` applies `CFC.sqrt` to `iteratedSqrt n T`. -/
@[simp, grind =]
theorem iteratedSqrt_succ (n : ℕ) (T : H →L[ℂ] H) :
    iteratedSqrt (n + 1) T = CFC.sqrt (iteratedSqrt n T) :=
  Function.iterate_succ_apply' CFC.sqrt n T

/-- Every iterated square root `iteratedSqrt n T` of a positive bounded operator `T` is positive. -/
theorem isPositive_iteratedSqrt {T : H →L[ℂ] H} (hT : T.IsPositive) (n : ℕ) :
    (iteratedSqrt n T).IsPositive := by
  induction n with
  | zero => simpa only [iteratedSqrt_zero] using hT
  | succ k ih =>
    rw [iteratedSqrt_succ]
    exact isPositive_cfcSqrt ih

/-- For a positive bounded operator `T` and any `n : ℕ`, `iteratedSqrt n T` is a unit if and only
if `T` is a unit. -/
theorem isUnit_iteratedSqrt_iff {T : H →L[ℂ] H} (hT : T.IsPositive) (n : ℕ) :
    IsUnit (iteratedSqrt n T) ↔ IsUnit T := by
  induction n with
  | zero => simp only [iteratedSqrt_zero]
  | succ k ih =>
    rw [iteratedSqrt_succ, isUnit_cfcSqrt_iff (isPositive_iteratedSqrt hT k), ih]

/-- For a positive bounded operator `T` and any `n : ℕ`, `iteratedSqrt n T` is bijective if and
only if `T` is bijective. -/
theorem bijective_iteratedSqrt_iff {T : H →L[ℂ] H} (hT : T.IsPositive) (n : ℕ) :
    Function.Bijective (iteratedSqrt n T : H →L[ℂ] H) ↔ Function.Bijective T := by
  rw [← isUnit_iff_bijective, ← isUnit_iff_bijective, isUnit_iteratedSqrt_iff hT n]

/-- For a positive bounded operator `T` and any `n : ℕ`,
`‖iteratedSqrt n T‖ = ‖T‖ ^ ((1 / 2 : ℝ) ^ n)`. -/
theorem norm_iteratedSqrt {T : H →L[ℂ] H} (hT : T.IsPositive) (n : ℕ) :
    ‖iteratedSqrt n T‖ = ‖T‖ ^ ((1 / 2 : ℝ) ^ n) := by
  induction n with
  | zero => simp only [iteratedSqrt_zero, pow_zero, Real.rpow_one]
  | succ k ih =>
    rw [iteratedSqrt_succ, norm_cfcSqrt_eq_rpow_half (isPositive_iteratedSqrt hT k), ih,
      ← Real.rpow_mul (norm_nonneg T), ← pow_succ]

private lemma cfcSqrt_mul_cfcSqrt_eq_one_of_mul_eq_one {A B : H →L[ℂ] H}
    (hA : A.IsPositive) (hB : B.IsPositive) (hAB : A * B = 1) (hBA : B * A = 1) :
    CFC.sqrt A * CFC.sqrt B = 1 := by
  have hcomm : Commute A B := hAB.trans hBA.symm
  have hcomm_sqrt : Commute (CFC.sqrt A) (CFC.sqrt B) :=
    ((Commute.cfcₙ_nnreal hcomm NNReal.sqrt).symm.cfcₙ_nnreal NNReal.sqrt).symm
  have hpos_prod : (CFC.sqrt A * CFC.sqrt B).IsPositive :=
    isPositive_mul_of_commute (isPositive_cfcSqrt hA) (isPositive_cfcSqrt hB) hcomm_sqrt.eq
  have hsq : (CFC.sqrt A * CFC.sqrt B) ^ 2 = 1 := by
    calc (CFC.sqrt A * CFC.sqrt B) ^ 2
        = CFC.sqrt A * (CFC.sqrt B * CFC.sqrt A) * CFC.sqrt B := by
            simp only [sq, mul_assoc]
      _ = (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt B * CFC.sqrt B) := by
            rw [hcomm_sqrt.symm.eq]; simp only [mul_assoc]
      _ = 1 := by rw [cfcSqrt_mul_self hA, cfcSqrt_mul_self hB, hAB]
  simpa only [CFC.sqrt_one] using eq_cfcSqrt_of_isPositive_sq_eq isPositive_one hpos_prod hsq

private lemma iteratedSqrt_mul_symm_and_symm_mul {e : H ≃L[ℂ] H}
    (hT : (e : H →L[ℂ] H).IsPositive) (n : ℕ) :
    iteratedSqrt n (e : H →L[ℂ] H) * iteratedSqrt n (e.symm : H →L[ℂ] H) = 1 ∧
      iteratedSqrt n (e.symm : H →L[ℂ] H) * iteratedSqrt n (e : H →L[ℂ] H) = 1 := by
  induction n with
  | zero =>
    simp only [iteratedSqrt_zero]
    exact ⟨by ext x; simp, by ext x; simp⟩
  | succ k ih =>
    rw [iteratedSqrt_succ, iteratedSqrt_succ]
    have hk₁ := isPositive_iteratedSqrt hT k
    have hk₂ := isPositive_iteratedSqrt (isPositive_symm_of_isPositive hT) k
    exact ⟨cfcSqrt_mul_cfcSqrt_eq_one_of_mul_eq_one hk₁ hk₂ ih.1 ih.2,
      cfcSqrt_mul_cfcSqrt_eq_one_of_mul_eq_one hk₂ hk₁ ih.2 ih.1⟩

/-- For a positive continuous linear equivalence `e : H ≃L[ℂ] H` and `n : ℕ`,
`iteratedSqrt n e * iteratedSqrt n e.symm = 1`. -/
theorem iteratedSqrt_mul_iteratedSqrt_symm {e : H ≃L[ℂ] H} (hT : (e : H →L[ℂ] H).IsPositive)
    (n : ℕ) : iteratedSqrt n (e : H →L[ℂ] H) * iteratedSqrt n (e.symm : H →L[ℂ] H) = 1 :=
  (iteratedSqrt_mul_symm_and_symm_mul hT n).1

/-- For a positive continuous linear equivalence `e : H ≃L[ℂ] H` and `n : ℕ`,
`iteratedSqrt n e.symm * iteratedSqrt n e = 1`. -/
theorem iteratedSqrt_symm_mul_iteratedSqrt {e : H ≃L[ℂ] H} (hT : (e : H →L[ℂ] H).IsPositive)
    (n : ℕ) : iteratedSqrt n (e.symm : H →L[ℂ] H) * iteratedSqrt n (e : H →L[ℂ] H) = 1 :=
  (iteratedSqrt_mul_symm_and_symm_mul hT n).2

/-- For a positive continuous linear equivalence `e : H ≃L[ℂ] H` and `n : ℕ`, the inverse of
`ContinuousLinearEquiv.ofBijective (iteratedSqrt n e)` coincides with
`ContinuousLinearEquiv.ofBijective (iteratedSqrt n e.symm)`. -/
theorem symm_ofBijective_iteratedSqrt {e : H ≃L[ℂ] H} (hT : (e : H →L[ℂ] H).IsPositive)
    (n : ℕ) :
    (ContinuousLinearEquiv.ofBijective (iteratedSqrt n (e : H →L[ℂ] H))
      (LinearMap.ker_eq_bot.mpr ((bijective_iteratedSqrt_iff hT n).mpr e.bijective).1)
      (LinearMap.range_eq_top.mpr ((bijective_iteratedSqrt_iff hT n).mpr e.bijective).2)).symm =
    ContinuousLinearEquiv.ofBijective (iteratedSqrt n (e.symm : H →L[ℂ] H))
      (LinearMap.ker_eq_bot.mpr
        ((bijective_iteratedSqrt_iff (isPositive_symm_of_isPositive hT) n).mpr e.symm.bijective).1)
      (LinearMap.range_eq_top.mpr
        ((bijective_iteratedSqrt_iff (isPositive_symm_of_isPositive hT) n).mpr
          e.symm.bijective).2) := by
  set e₁ := ContinuousLinearEquiv.ofBijective (iteratedSqrt n (e : H →L[ℂ] H))
    (LinearMap.ker_eq_bot.mpr ((bijective_iteratedSqrt_iff hT n).mpr e.bijective).1)
    (LinearMap.range_eq_top.mpr ((bijective_iteratedSqrt_iff hT n).mpr e.bijective).2)
  ext x
  apply e₁.injective
  rw [e₁.apply_symm_apply]
  simp only [e₁, ContinuousLinearEquiv.coeFn_ofBijective]
  exact (DFunLike.congr_fun (iteratedSqrt_mul_iteratedSqrt_symm hT n) x).symm

/-- Coerced to continuous linear maps `H →L[ℂ] H`, the inverse of
`ContinuousLinearEquiv.ofBijective (iteratedSqrt n e)` equals
`ContinuousLinearEquiv.ofBijective (iteratedSqrt n e.symm)` (and hence `iteratedSqrt n e.symm`). -/
theorem coe_symm_ofBijective_iteratedSqrt {e : H ≃L[ℂ] H} (hT : (e : H →L[ℂ] H).IsPositive)
    (n : ℕ) :
    (((ContinuousLinearEquiv.ofBijective (iteratedSqrt n (e : H →L[ℂ] H))
      (LinearMap.ker_eq_bot.mpr ((bijective_iteratedSqrt_iff hT n).mpr e.bijective).1)
      (LinearMap.range_eq_top.mpr
        ((bijective_iteratedSqrt_iff hT n).mpr e.bijective).2)).symm : H ≃L[ℂ] H) :
        H →L[ℂ] H) =
    (ContinuousLinearEquiv.ofBijective (iteratedSqrt n (e.symm : H →L[ℂ] H))
      (LinearMap.ker_eq_bot.mpr
        ((bijective_iteratedSqrt_iff (isPositive_symm_of_isPositive hT) n).mpr e.symm.bijective).1)
      (LinearMap.range_eq_top.mpr
        ((bijective_iteratedSqrt_iff (isPositive_symm_of_isPositive hT) n).mpr
          e.symm.bijective).2) : H →L[ℂ] H) :=
  congrArg ContinuousLinearEquiv.toContinuousLinearMap (symm_ofBijective_iteratedSqrt hT n)

/-- The operator norm of the inverse of `iteratedSqrt n e` for a positive continuous linear
equivalence `e : H ≃L[ℂ] H` equals `‖(e.symm : H →L[ℂ] H)‖ ^ ((1 / 2 : ℝ) ^ n)`. -/
theorem norm_coe_symm_ofBijective_iteratedSqrt {e : H ≃L[ℂ] H} (hT : (e : H →L[ℂ] H).IsPositive)
    (n : ℕ) :
    ‖(((ContinuousLinearEquiv.ofBijective (iteratedSqrt n (e : H →L[ℂ] H))
      (LinearMap.ker_eq_bot.mpr ((bijective_iteratedSqrt_iff hT n).mpr e.bijective).1)
      (LinearMap.range_eq_top.mpr
        ((bijective_iteratedSqrt_iff hT n).mpr e.bijective).2)).symm : H ≃L[ℂ] H) :
        H →L[ℂ] H)‖ =
      ‖(e.symm : H →L[ℂ] H)‖ ^ ((1 / 2 : ℝ) ^ n) := by
  rw [coe_symm_ofBijective_iteratedSqrt hT n, ContinuousLinearEquiv.coe_ofBijective,
    norm_iteratedSqrt (isPositive_symm_of_isPositive hT) n]

/-! ### Loewner Dominance and Invertibility -/

/-- Every positive bounded operator `T` satisfies `((‖T‖ : ℂ) • 1 - T).IsPositive`. -/
theorem isPositive_norm_smul_one_sub {T : H →L[ℂ] H} (hT : T.IsPositive) :
    ((‖T‖ : ℂ) • (1 : H →L[ℂ] H) - T).IsPositive := by
  have hle : T ≤ algebraMap ℝ (H →L[ℂ] H) ‖T‖ :=
    IsSelfAdjoint.le_algebraMap_norm_self T hT.isSelfAdjoint
  rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, le_def] at hle
  exact hle

/-- If `P₁` and `P₂` are positive bounded operators on a complex Hilbert space such that
`P₂ - P₁` is positive and `P₁` is a unit, then `P₂` is a unit. -/
theorem isUnit_of_isPositive_sub_of_isUnit {P₁ P₂ : H →L[ℂ] H} (hP₁ : P₁.IsPositive)
    (hP₂ : P₂.IsPositive) (hle : (P₂ - P₁).IsPositive) (hU : IsUnit P₁) : IsUnit P₂ := by
  obtain _ | _ := subsingleton_or_nontrivial (H →L[ℂ] H)
  · exact isUnit_of_subsingleton P₂
  · rw [← spectrum.zero_notMem_iff ℝ]
    have hsp₁ : IsStrictlyPositive P₁ := hU.isStrictlyPositive (nonneg_iff_isPositive.mpr hP₁)
    obtain ⟨r, hr, hr_le⟩ :=
      (CFC.exists_pos_algebraMap_le_iff P₁ hP₁.isSelfAdjoint).mpr fun x hx ↦ hsp₁.spectrum_pos hx
    have hr_P₂ : algebraMap ℝ (H →L[ℂ] H) r ≤ P₂ := hr_le.trans (le_def.mpr hle)
    intro h0
    exact hr.not_ge ((algebraMap_le_iff_le_spectrum (ha := hP₂.isSelfAdjoint)).mp hr_P₂ 0 h0)

/-- If `P₁` and `P₂` are positive bounded operators on a complex Hilbert space such that
`P₂ - P₁` is positive and `P₁` is bijective, then `P₂` is bijective. -/
theorem bijective_of_isPositive_sub_of_bijective {P₁ P₂ : H →L[ℂ] H} (hP₁ : P₁.IsPositive)
    (hP₂ : P₂.IsPositive) (hle : (P₂ - P₁).IsPositive) (hB : Function.Bijective P₁) :
    Function.Bijective P₂ :=
  isUnit_iff_bijective.mp
    (isUnit_of_isPositive_sub_of_isUnit hP₁ hP₂ hle (isUnit_iff_bijective.mpr hB))

/-! ### Jordan Decomposition of Self-Adjoint Operators -/

/-- The positive Jordan part `(1 / 2) • (CFC.sqrt (T ^ 2) + T)` of a bounded operator `T`. -/
def jordanPosPart (T : H →L[ℂ] H) : H →L[ℂ] H :=
  (1 / 2 : ℂ) • (CFC.sqrt (T ^ 2) + T)

/-- Definitional equation for `ContinuousLinearMap.jordanPosPart`. -/
theorem jordanPosPart_def (T : H →L[ℂ] H) :
    jordanPosPart T = (1 / 2 : ℂ) • (CFC.sqrt (T ^ 2) + T) := rfl

/-- The negative Jordan part `(1 / 2) • (CFC.sqrt (T ^ 2) - T)` of a bounded operator `T`. -/
def jordanNegPart (T : H →L[ℂ] H) : H →L[ℂ] H :=
  (1 / 2 : ℂ) • (CFC.sqrt (T ^ 2) - T)

/-- Definitional equation for `ContinuousLinearMap.jordanNegPart`. -/
theorem jordanNegPart_def (T : H →L[ℂ] H) :
    jordanNegPart T = (1 / 2 : ℂ) • (CFC.sqrt (T ^ 2) - T) := rfl

/-- The positive Jordan part of `0` is `0`. -/
@[simp, grind =]
theorem jordanPosPart_zero : jordanPosPart (0 : H →L[ℂ] H) = 0 := by
  simp [jordanPosPart_def]

/-- The negative Jordan part of `0` is `0`. -/
@[simp, grind =]
theorem jordanNegPart_zero : jordanNegPart (0 : H →L[ℂ] H) = 0 := by
  simp [jordanNegPart_def]

/-- The square `T ^ 2` of any self-adjoint bounded operator `T` is positive. -/
theorem isPositive_sq_of_isSelfAdjoint {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    (T ^ 2).IsPositive := by
  rw [sq]
  nth_rw 1 [← hT.adjoint_eq]
  exact isPositive_adjoint_mul_self T

/-- For a self-adjoint bounded operator `T`, `jordanPosPart T` agrees with the continuous
functional calculus positive part `T⁺`. -/
theorem jordanPosPart_eq_posPart {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    jordanPosPart T = T⁺ := by
  have habs : CFC.sqrt (T ^ 2) = CFC.abs T := by
    rw [CFC.abs, sq, hT.star_eq]
  rw [jordanPosPart_def, habs, CFC.abs_add_self T hT, ← Nat.cast_smul_eq_nsmul ℂ 2, smul_smul]
  norm_num

/-- For a self-adjoint bounded operator `T`, `jordanNegPart T` agrees with the continuous
functional calculus negative part `T⁻`. -/
theorem jordanNegPart_eq_negPart {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    jordanNegPart T = T⁻ := by
  have habs : CFC.sqrt (T ^ 2) = CFC.abs T := by
    rw [CFC.abs, sq, hT.star_eq]
  rw [jordanNegPart_def, habs, CFC.abs_sub_self T hT, ← Nat.cast_smul_eq_nsmul ℂ 2, smul_smul]
  norm_num

/-- For a self-adjoint bounded operator `T`, `jordanPosPart T` is positive. -/
theorem isPositive_jordanPosPart {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    (jordanPosPart T).IsPositive := by
  rw [jordanPosPart_eq_posPart hT, ← nonneg_iff_isPositive]
  exact CFC.posPart_nonneg T

/-- For a self-adjoint bounded operator `T`, `jordanNegPart T` is positive. -/
theorem isPositive_jordanNegPart {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    (jordanNegPart T).IsPositive := by
  rw [jordanNegPart_eq_negPart hT, ← nonneg_iff_isPositive]
  exact CFC.negPart_nonneg T

/-- Subtracting `jordanNegPart T` from `jordanPosPart T` recovers `T`. -/
@[simp, grind =]
theorem jordanPosPart_sub_jordanNegPart (T : H →L[ℂ] H) :
    jordanPosPart T - jordanNegPart T = T := by
  rw [jordanPosPart_def, jordanNegPart_def, ← smul_sub, add_sub_sub_cancel, ← two_smul ℂ T,
    smul_smul]
  norm_num

/-- Every bounded operator `T` equals `jordanPosPart T - jordanNegPart T`. -/
theorem eq_jordanPosPart_sub_jordanNegPart (T : H →L[ℂ] H) :
    T = jordanPosPart T - jordanNegPart T :=
  (jordanPosPart_sub_jordanNegPart T).symm

/-- For a self-adjoint bounded operator `T`, `jordanPosPart T` and `jordanNegPart T` have zero
product. -/
theorem jordanPosPart_mul_jordanNegPart {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    jordanPosPart T * jordanNegPart T = 0 := by
  rw [jordanPosPart_eq_posPart hT, jordanNegPart_eq_negPart hT, CFC.posPart_mul_negPart]

/-- Uniqueness of the Jordan decomposition: if `T` is self-adjoint, `P₁` and `P₂` are positive,
`T = P₁ - P₂`, and `P₁ * P₂ = 0`, then `P₁ = jordanPosPart T` and `P₂ = jordanNegPart T`. -/
theorem eq_jordanPosPart_and_eq_jordanNegPart {T P₁ P₂ : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hP₁ : P₁.IsPositive) (hP₂ : P₂.IsPositive) (hsub : T = P₁ - P₂) (hmul : P₁ * P₂ = 0) :
    P₁ = jordanPosPart T ∧ P₂ = jordanNegPart T := by
  obtain ⟨h₁, h₂⟩ := CFC.posPart_negPart_unique hsub hmul
    (nonneg_iff_isPositive.mpr hP₁) (nonneg_iff_isPositive.mpr hP₂)
  rw [← jordanPosPart_eq_posPart hT] at h₁
  rw [← jordanNegPart_eq_negPart hT] at h₂
  exact ⟨h₁.symm, h₂.symm⟩

/-- Every self-adjoint bounded operator `T` on a complex Hilbert space admits a unique pair
`(P₁, P₂)` of positive bounded operators satisfying `T = P₁ - P₂` and `P₁ * P₂ = 0`. -/
theorem existsUnique_jordan_decomposition {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    ∃! P : (H →L[ℂ] H) × (H →L[ℂ] H),
      P.1.IsPositive ∧ P.2.IsPositive ∧ T = P.1 - P.2 ∧ P.1 * P.2 = 0 := by
  refine ⟨(jordanPosPart T, jordanNegPart T),
    ⟨isPositive_jordanPosPart hT, isPositive_jordanNegPart hT,
      eq_jordanPosPart_sub_jordanNegPart T, jordanPosPart_mul_jordanNegPart hT⟩, ?_⟩
  rintro ⟨P₁, P₂⟩ ⟨hP₁, hP₂, hsub, hmul⟩
  obtain ⟨rfl, rfl⟩ := eq_jordanPosPart_and_eq_jordanNegPart hT hP₁ hP₂ hsub hmul
  rfl

/-- For any self-adjoint bounded operator `T`, `1 + jordanPosPart T` is bijective. -/
theorem bijective_one_add_jordanPosPart {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    Function.Bijective (1 + jordanPosPart T : H →L[ℂ] H) :=
  bijective_one_add_of_isPositive (isPositive_jordanPosPart hT)

/-- For any self-adjoint bounded operator `T`, `1 + jordanNegPart T` is bijective. -/
theorem bijective_one_add_jordanNegPart {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    Function.Bijective (1 + jordanNegPart T : H →L[ℂ] H) :=
  bijective_one_add_of_isPositive (isPositive_jordanNegPart hT)

/-! ### Unitary and Cartesian Decompositions -/

/-- If `T : H →L[ℂ] H` is self-adjoint and `‖T‖ ≤ 1`, then `1 - T ^ 2` is positive. -/
theorem isPositive_one_sub_sq {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (hnorm : ‖T‖ ≤ 1) :
    (1 - T ^ 2).IsPositive := by
  rw [← nonneg_iff_isPositive, sub_nonneg,
    ← CStarAlgebra.norm_le_one_iff_of_nonneg (T ^ 2)
      (nonneg_iff_isPositive.mpr (isPositive_sq_of_isSelfAdjoint hT)),
    sq, hT.norm_mul_self, sq_le_one_iff₀ (norm_nonneg T)]
  exact hnorm

/-- If `T : H →L[ℂ] H` is self-adjoint and `‖T‖ ≤ 1`, then `T + I • CFC.sqrt (1 - T ^ 2)` is
unitary. -/
theorem add_I_smul_cfcSqrt_one_sub_sq_mem_unitary {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hnorm : ‖T‖ ≤ 1) :
    T + Complex.I • CFC.sqrt (1 - T ^ 2) ∈ unitary (H →L[ℂ] H) :=
  hT.self_add_I_smul_cfcSqrt_sub_sq_mem_unitary T hnorm

/-- If `T : H →L[ℂ] H` is self-adjoint and `‖T‖ ≤ 1`, then `T - I • CFC.sqrt (1 - T ^ 2)` is
unitary. -/
theorem sub_I_smul_cfcSqrt_one_sub_sq_mem_unitary {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hnorm : ‖T‖ ≤ 1) :
    T - Complex.I • CFC.sqrt (1 - T ^ 2) ∈ unitary (H →L[ℂ] H) := by
  have hstar : star (T + Complex.I • CFC.sqrt (1 - T ^ 2)) =
      T - Complex.I • CFC.sqrt (1 - T ^ 2) := by
    rw [star_add, hT.star_eq, star_smul, Complex.star_def, Complex.conj_I,
      (CFC.sqrt_nonneg (1 - T ^ 2)).isSelfAdjoint.star_eq, neg_smul]
    abel
  rw [← hstar]
  exact Unitary.star_mem (add_I_smul_cfcSqrt_one_sub_sq_mem_unitary hT hnorm)

/-- If `T : H →L[ℂ] H` is self-adjoint and `‖T‖ ≤ 1`, then `T + I • CFC.sqrt (1 - T ^ 2)` is
bijective. -/
theorem bijective_add_I_smul_cfcSqrt_one_sub_sq {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hnorm : ‖T‖ ≤ 1) :
    Function.Bijective (T + Complex.I • CFC.sqrt (1 - T ^ 2) : H →L[ℂ] H) :=
  isUnit_iff_bijective.mp
    (isUnit_of_mem_unitary (add_I_smul_cfcSqrt_one_sub_sq_mem_unitary hT hnorm))

/-- If `T : H →L[ℂ] H` is self-adjoint and `‖T‖ ≤ 1`, then `T - I • CFC.sqrt (1 - T ^ 2)` is
bijective. -/
theorem bijective_sub_I_smul_cfcSqrt_one_sub_sq {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hnorm : ‖T‖ ≤ 1) :
    Function.Bijective (T - Complex.I • CFC.sqrt (1 - T ^ 2) : H →L[ℂ] H) :=
  isUnit_iff_bijective.mp
    (isUnit_of_mem_unitary (sub_I_smul_cfcSqrt_one_sub_sq_mem_unitary hT hnorm))

/-- Decomposition of `T` as the average of `T + I • CFC.sqrt (1 - T ^ 2)` and
`T - I • CFC.sqrt (1 - T ^ 2)`. -/
theorem eq_half_smul_add_sub_I_smul_cfcSqrt_one_sub_sq (T : H →L[ℂ] H) :
    T = (1 / 2 : ℂ) • (T + Complex.I • CFC.sqrt (1 - T ^ 2)) +
      (1 / 2 : ℂ) • (T - Complex.I • CFC.sqrt (1 - T ^ 2)) := by
  rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ T, smul_smul]
  norm_num

/-- For any self-adjoint bounded operator `T : H →L[ℂ] H`,
`((‖T‖ : ℂ) ^ 2 • 1 - T ^ 2)` is positive. -/
theorem isPositive_norm_sq_smul_one_sub_sq {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    ((‖T‖ : ℂ) ^ 2 • (1 : H →L[ℂ] H) - T ^ 2).IsPositive := by
  have hle : star T * T ≤ algebraMap ℝ (H →L[ℂ] H) (‖T‖ ^ 2) :=
    CStarAlgebra.star_mul_le_algebraMap_norm_sq T
  rw [hT.star_eq, ← sq, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul,
    Complex.ofReal_pow, le_def] at hle
  exact hle

private lemma cfcSqrt_norm_sq_smul_one_sub_sq_eq {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hT0 : T ≠ 0) :
    let S := (1 / (‖T‖ : ℂ)) • T
    IsSelfAdjoint S ∧ ‖S‖ ≤ 1 ∧
      CFC.sqrt ((‖T‖ : ℂ) ^ 2 • (1 : H →L[ℂ] H) - T ^ 2) =
        (‖T‖ : ℂ) • CFC.sqrt (1 - S ^ 2) := by
  intro S
  have hr_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
  have hr_ne : (‖T‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hS_sa : IsSelfAdjoint S := by
    rw [IsSelfAdjoint, star_smul, Complex.star_def, map_div₀, map_one, Complex.conj_ofReal,
      hT.star_eq]
  have hS_norm : ‖S‖ ≤ 1 := by
    rw [norm_smul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      one_div_mul_cancel hr_pos.ne']
  have h1S_pos : (1 - S ^ 2).IsPositive := isPositive_one_sub_sq hS_sa hS_norm
  have hscaled_pos : ((‖T‖ : ℂ) • CFC.sqrt (1 - S ^ 2)).IsPositive :=
    (isPositive_cfcSqrt h1S_pos).smul_of_nonneg (RCLike.ofReal_nonneg.mpr hr_pos.le)
  have hscaled_sq : ((‖T‖ : ℂ) • CFC.sqrt (1 - S ^ 2)) ^ 2 =
      (‖T‖ : ℂ) ^ 2 • (1 : H →L[ℂ] H) - T ^ 2 := by
    rw [smul_pow, cfcSqrt_sq h1S_pos, smul_sub, smul_pow, smul_smul, ← mul_pow,
      mul_one_div_cancel hr_ne, one_pow, one_smul]
  exact ⟨hS_sa, hS_norm,
    (eq_cfcSqrt_of_isPositive_sq_eq (isPositive_norm_sq_smul_one_sub_sq hT) hscaled_pos
      hscaled_sq).symm⟩

/-- For a nonzero self-adjoint bounded operator `T : H →L[ℂ] H`,
`(1 / ‖T‖) • (T + I • CFC.sqrt (‖T‖ ^ 2 • 1 - T ^ 2))` is unitary. -/
theorem inv_norm_smul_add_I_smul_cfcSqrt_mem_unitary {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hT0 : T ≠ 0) :
    (1 / (‖T‖ : ℂ)) • (T + Complex.I • CFC.sqrt ((‖T‖ : ℂ) ^ 2 • 1 - T ^ 2)) ∈
      unitary (H →L[ℂ] H) := by
  obtain ⟨hS_sa, hS_norm, hsqrt⟩ := cfcSqrt_norm_sq_smul_one_sub_sq_eq hT hT0
  set S := (1 / (‖T‖ : ℂ)) • T
  have heq : (1 / (‖T‖ : ℂ)) • (T + Complex.I • CFC.sqrt ((‖T‖ : ℂ) ^ 2 • 1 - T ^ 2)) =
      S + Complex.I • CFC.sqrt (1 - S ^ 2) := by
    have hr_ne : (‖T‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hT0).ne'
    rw [hsqrt, smul_add, smul_comm Complex.I (‖T‖ : ℂ), ← smul_assoc, smul_eq_mul,
      one_div_mul_cancel hr_ne, one_smul]
  rw [heq]
  exact add_I_smul_cfcSqrt_one_sub_sq_mem_unitary hS_sa hS_norm

/-- For a nonzero self-adjoint bounded operator `T : H →L[ℂ] H`,
`(1 / ‖T‖) • (T - I • CFC.sqrt (‖T‖ ^ 2 • 1 - T ^ 2))` is unitary. -/
theorem inv_norm_smul_sub_I_smul_cfcSqrt_mem_unitary {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hT0 : T ≠ 0) :
    (1 / (‖T‖ : ℂ)) • (T - Complex.I • CFC.sqrt ((‖T‖ : ℂ) ^ 2 • 1 - T ^ 2)) ∈
      unitary (H →L[ℂ] H) := by
  obtain ⟨hS_sa, hS_norm, hsqrt⟩ := cfcSqrt_norm_sq_smul_one_sub_sq_eq hT hT0
  set S := (1 / (‖T‖ : ℂ)) • T
  have heq : (1 / (‖T‖ : ℂ)) • (T - Complex.I • CFC.sqrt ((‖T‖ : ℂ) ^ 2 • 1 - T ^ 2)) =
      S - Complex.I • CFC.sqrt (1 - S ^ 2) := by
    have hr_ne : (‖T‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hT0).ne'
    rw [hsqrt, smul_sub, smul_comm Complex.I (‖T‖ : ℂ), ← smul_assoc, smul_eq_mul,
      one_div_mul_cancel hr_ne, one_smul]
  rw [heq]
  exact sub_I_smul_cfcSqrt_one_sub_sq_mem_unitary hS_sa hS_norm

/-- For a nonzero self-adjoint bounded operator `T : H →L[ℂ] H`,
`(1 / ‖T‖) • (T + I • CFC.sqrt (‖T‖ ^ 2 • 1 - T ^ 2))` is bijective. -/
theorem bijective_inv_norm_smul_add_I_smul_cfcSqrt {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hT0 : T ≠ 0) :
    Function.Bijective
      ((1 / (‖T‖ : ℂ)) • (T + Complex.I • CFC.sqrt ((‖T‖ : ℂ) ^ 2 • 1 - T ^ 2)) :
        H →L[ℂ] H) :=
  isUnit_iff_bijective.mp
    (isUnit_of_mem_unitary (inv_norm_smul_add_I_smul_cfcSqrt_mem_unitary hT hT0))

/-- For a nonzero self-adjoint bounded operator `T : H →L[ℂ] H`,
`(1 / ‖T‖) • (T - I • CFC.sqrt (‖T‖ ^ 2 • 1 - T ^ 2))` is bijective. -/
theorem bijective_inv_norm_smul_sub_I_smul_cfcSqrt {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    (hT0 : T ≠ 0) :
    Function.Bijective
      ((1 / (‖T‖ : ℂ)) • (T - Complex.I • CFC.sqrt ((‖T‖ : ℂ) ^ 2 • 1 - T ^ 2)) :
        H →L[ℂ] H) :=
  isUnit_iff_bijective.mp
    (isUnit_of_mem_unitary (inv_norm_smul_sub_I_smul_cfcSqrt_mem_unitary hT hT0))

/-- For every bounded operator `T : H →L[ℂ] H`, `T + T†` is self-adjoint. -/
theorem isSelfAdjoint_add_adjoint (T : H →L[ℂ] H) : IsSelfAdjoint (T + T†) := by
  rw [IsSelfAdjoint, star_add, star_eq_adjoint, star_eq_adjoint, adjoint_adjoint, add_comm]

/-- For every bounded operator `T : H →L[ℂ] H`, `-I • (T - T†)` is self-adjoint. -/
theorem isSelfAdjoint_neg_I_smul_sub_adjoint (T : H →L[ℂ] H) :
    IsSelfAdjoint (-Complex.I • (T - T†)) := by
  rw [IsSelfAdjoint, star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg, star_sub,
    star_eq_adjoint, star_eq_adjoint, adjoint_adjoint, ← neg_sub T (T†), smul_neg, neg_smul]

/-- For every bounded operator `T : H →L[ℂ] H`, `(-I • (T - T†)) ^ 2 = -(T - T†) ^ 2`. -/
theorem neg_I_smul_sub_adjoint_sq (T : H →L[ℂ] H) :
    (-Complex.I • (T - T†)) ^ 2 = -(T - T†) ^ 2 := by
  rw [smul_pow, neg_sq, Complex.I_sq, neg_one_smul]

/-- Cartesian decomposition `T = (1 / 2) • (T + T†) + (I / 2) • (-I • (T - T†))` of any bounded
operator `T : H →L[ℂ] H` into self-adjoint operators. -/
theorem eq_cartesian_decomposition (T : H →L[ℂ] H) :
    T = (1 / 2 : ℂ) • (T + T†) + (Complex.I / 2 : ℂ) • (-Complex.I • (T - T†)) := by
  have hI : (Complex.I / 2 : ℂ) * (-Complex.I) = (1 / 2 : ℂ) := by
    rw [div_mul_eq_mul_div, mul_neg, Complex.I_mul_I, neg_neg]
  rw [smul_smul, hI, ← smul_add, add_add_sub_cancel, ← two_smul ℂ T, smul_smul]
  norm_num

/-- For every bounded operator `T : H →L[ℂ] H`,
`((‖T - T†‖ : ℂ) ^ 2 • 1 + (T - T†) ^ 2)` is positive. -/
theorem isPositive_norm_sq_smul_one_add_sub_adjoint_sq (T : H →L[ℂ] H) :
    ((‖T - T†‖ : ℂ) ^ 2 • (1 : H →L[ℂ] H) + (T - T†) ^ 2).IsPositive := by
  have h := isPositive_norm_sq_smul_one_sub_sq (isSelfAdjoint_neg_I_smul_sub_adjoint T)
  rwa [norm_smul, norm_neg, Complex.norm_I, one_mul, neg_I_smul_sub_adjoint_sq, sub_neg_eq_add] at h

private lemma neg_I_smul_sub_adjoint_norm_and_rad (T : H →L[ℂ] H) :
    ‖-Complex.I • (T - T†)‖ = ‖T - T†‖ ∧
      (‖-Complex.I • (T - T†)‖ : ℂ) ^ 2 • (1 : H →L[ℂ] H) - (-Complex.I • (T - T†)) ^ 2 =
        (‖T - T†‖ : ℂ) ^ 2 • 1 + (T - T†) ^ 2 := by
  have hnorm : ‖-Complex.I • (T - T†)‖ = ‖T - T†‖ := by
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact ⟨hnorm, by rw [hnorm, neg_I_smul_sub_adjoint_sq, sub_neg_eq_add]⟩

/-- If `T - T† ≠ 0`, then
`(-I / ‖T - T†‖) • (T - T† - CFC.sqrt (‖T - T†‖ ^ 2 • 1 + (T - T†) ^ 2))` is unitary. -/
theorem neg_I_div_norm_smul_sub_cfcSqrt_mem_unitary {T : H →L[ℂ] H} (hT : T - T† ≠ 0) :
    (-Complex.I / (‖T - T†‖ : ℂ)) •
      (T - T† - CFC.sqrt ((‖T - T†‖ : ℂ) ^ 2 • 1 + (T - T†) ^ 2)) ∈
      unitary (H →L[ℂ] H) := by
  have hS0 : -Complex.I • (T - T†) ≠ 0 := smul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hT
  have hmem := inv_norm_smul_add_I_smul_cfcSqrt_mem_unitary
    (isSelfAdjoint_neg_I_smul_sub_adjoint T) hS0
  obtain ⟨hnorm, hrad⟩ := neg_I_smul_sub_adjoint_norm_and_rad T
  rw [hrad, hnorm] at hmem
  convert hmem using 1
  set R := CFC.sqrt ((‖T - T†‖ : ℂ) ^ 2 • 1 + (T - T†) ^ 2)
  set A := T - T†
  symm
  rw [smul_add, smul_sub (-Complex.I / (‖A‖ : ℂ)) A R, smul_smul, smul_smul, sub_eq_add_neg,
    ← neg_smul]
  congr 1 <;> congr 1 <;> ring

/-- If `T - T† ≠ 0`, then
`(-I / ‖T - T†‖) • (T - T† + CFC.sqrt (‖T - T†‖ ^ 2 • 1 + (T - T†) ^ 2))` is unitary. -/
theorem neg_I_div_norm_smul_add_cfcSqrt_mem_unitary {T : H →L[ℂ] H} (hT : T - T† ≠ 0) :
    (-Complex.I / (‖T - T†‖ : ℂ)) •
      (T - T† + CFC.sqrt ((‖T - T†‖ : ℂ) ^ 2 • 1 + (T - T†) ^ 2)) ∈
      unitary (H →L[ℂ] H) := by
  have hS0 : -Complex.I • (T - T†) ≠ 0 := smul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hT
  have hmem := inv_norm_smul_sub_I_smul_cfcSqrt_mem_unitary
    (isSelfAdjoint_neg_I_smul_sub_adjoint T) hS0
  obtain ⟨hnorm, hrad⟩ := neg_I_smul_sub_adjoint_norm_and_rad T
  rw [hrad, hnorm] at hmem
  convert hmem using 1
  set R := CFC.sqrt ((‖T - T†‖ : ℂ) ^ 2 • 1 + (T - T†) ^ 2)
  set A := T - T†
  symm
  rw [smul_sub, smul_add, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 1 <;> congr 1 <;> ring

/-- If `T - T† ≠ 0`, then
`(-I / ‖T - T†‖) • (T - T† - CFC.sqrt (‖T - T†‖ ^ 2 • 1 + (T - T†) ^ 2))` is bijective. -/
theorem bijective_neg_I_div_norm_smul_sub_cfcSqrt {T : H →L[ℂ] H} (hT : T - T† ≠ 0) :
    Function.Bijective ((-Complex.I / (‖T - T†‖ : ℂ)) •
      (T - T† - CFC.sqrt ((‖T - T†‖ : ℂ) ^ 2 • 1 + (T - T†) ^ 2)) : H →L[ℂ] H) :=
  isUnit_iff_bijective.mp
    (isUnit_of_mem_unitary (neg_I_div_norm_smul_sub_cfcSqrt_mem_unitary hT))

/-- If `T - T† ≠ 0`, then
`(-I / ‖T - T†‖) • (T - T† + CFC.sqrt (‖T - T†‖ ^ 2 • 1 + (T - T†) ^ 2))` is bijective. -/
theorem bijective_neg_I_div_norm_smul_add_cfcSqrt {T : H →L[ℂ] H} (hT : T - T† ≠ 0) :
    Function.Bijective ((-Complex.I / (‖T - T†‖ : ℂ)) •
      (T - T† + CFC.sqrt ((‖T - T†‖ : ℂ) ^ 2 • 1 + (T - T†) ^ 2)) : H →L[ℂ] H) :=
  isUnit_iff_bijective.mp
    (isUnit_of_mem_unitary (neg_I_div_norm_smul_add_cfcSqrt_mem_unitary hT))

end Complete

end Papers.arxiv_2410_09446

end

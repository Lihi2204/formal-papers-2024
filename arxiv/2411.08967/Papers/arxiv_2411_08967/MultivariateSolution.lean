module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham L. Giller, "An Analytic Solution for
   Asset Allocation with a Multivariate Laplace Distribution", arXiv:2411.08967 (v1),
   https://arxiv.org/abs/2411.08967. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2411_08967.Defs

import Papers.arxiv_2411_08967.BesselLaplaceScaling
import Papers.arxiv_2411_08967.MultivariateLaplaceLaw

/-!
# Analytic Solution for Asset Allocation with a Multivariate Laplace Distribution

This module formalizes Sections 4.2 through 4.6 of Graham L. Giller, *An Analytic Solution for
Asset Allocation with a Multivariate Laplace Distribution* (`arXiv:2411.08967v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Critical root and exact holding** (Section 4.2): `laplaceCriticalRoot_bounds`,
  `isCriticalRoot_laplaceCriticalRoot`, `isCriticalRoot_iff_eq_laplaceCriticalRoot`,
  `ellipsoidalHolding_eq_multivariateLaplaceHoldingSigma`,
  `mahalanobisDistSq_smul_cov`, `multivariateLaplaceHoldingSigma_eq_cov`, and positivity,
  monotonicity, and zero-limit properties of `exactOmega`.
- **Comparison with prior conjecture and univariate specialization** (Section 4.3):
  `exactOmega_one`, `conjecturedOmega_lt_exactOmega`, `two_mul_conjecturedOmega_lt_exactOmega`,
  `multivariateLaplaceHoldingCov_fin_one`, `conjecturedMultivariateHolding_fin_one`,
  `multivariateLaplacePDF_fin_one`, `variance_univariate_laplace_rescaled`, and holding
  divergence theorems in dimension `n \ge 1` and `n \ge 2`.
- **Large portfolio and large-`Z` limits** (Sections 4.4–4.5): `exactOmega_strictMono_dim`,
  `tendsto_exactOmega_atTop_const`, `tendsto_exactOmega_sqrt_nat`,
  `tendsto_exactOmega_sqrt_nat_div_two`, `tendsto_exactOmega_mul_sqrt_nat`,
  `exactOmega_isEquivalent_joint`, and `exactOmega_isEquivalent_abs`.
- **Lagrange-multiplier elimination, errata, and non-vacuity** (Section 4.6): `oneVec`,
  `mvoObjective`, `erroneousMvoObjective`, `fullInvestmentHolding_mvo_strictMax`,
  `multivariateLaplaceHoldingCov_eq_fullInvestmentHolding_of_budget`,
  `existsUnique_lam_budget_multivariateLaplaceHoldingCov`,
  `erratum_mvoObjective_counterexample_dim2`, `erratum_mvoObjective_counterexample_dim3`,
  `erratum_fullInvestmentHolding_not_unit_norm`, and `nonvacuity_multivariateLaplace_witness`.

## Source correspondence

- Section 4.2 (Eq. (217), `\eqnlab{mvlexact}`, Eq. (231), `\eqnlab{zprimez}`,
  `\eqnlab{mvlexact2}`, `\eqnlab{omegaexact}`): `laplaceCriticalRoot_bounds` through
  `tendsto_exactOmega_zero`.
- Section 4.3 (Eq. (261) and variance comparison): `exactOmega_one` through
  `multivariateLaplaceHoldingCov_ne_rescaled_conjectured`.
- Section 4.4 (Eqs. (275), (281), `\eqnlab{golden}`, Eq. (295)): `exactOmega_strictMono_dim`
  through `tendsto_exactOmega_mul_sqrt_nat`.
- Section 4.5 (Eq. (303)): `tendsto_exactOmega_reduced_div_atTop`,
  `exactOmega_isEquivalent_joint`, `exactOmega_isEquivalent_abs`.
- Section 4.6 (Eq. (313), `\eqnlab{markowitz1}`): `fullInvestmentHolding_budget` through
  `nonvacuity_multivariateLaplace_witness`.

## Formalization Notes

Section 4.6 contains two statement errors in `main.tex:312–323`:
1. The MVO objective at `main.tex:313` writes `h^T V^{-1} h` instead of `h^T V h`; we prove the
   sharp repaired theorem for `mvoObjective` and give concrete `Fin 2` and `Fin 3` counterexamples
   to the literal `erroneousMvoObjective`.
2. `main.tex:323` claims `fullInvestmentHolding` has Euclidean norm `1` ("a unit-vector in that
   space") from `h^T 1 = 1`; we give a concrete `Fin 2` counterexample with norm `\sqrt{5} \ne 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_08967

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Topology

section Helpers

private lemma inv_smul_matrix {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {c : ℝ} (hc : c ≠ 0) : (c • S)⁻¹ = c⁻¹ • S⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  have hu : IsUnit S.det := hS.det_pos.ne'.isUnit
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv S hu, smul_smul,
    mul_inv_cancel₀ hc, one_smul]

private lemma toEuclideanLin_inv_mul_self {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    V.toEuclideanLin (V⁻¹.toEuclideanLin x) = x := by
  have hu : IsUnit V.det := hV.det_pos.ne'.isUnit
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hu,
    Matrix.one_mulVec]

private lemma inner_toEuclideanLin_symm {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.PosDef) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, V.toEuclideanLin y⟫ = ⟪V.toEuclideanLin x, y⟫ := by
  have hsym : V.transpose = V := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hV.isHermitian.eq
  have h1 : ⟪x, V.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ V.mulVec y.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, mul_comm]
  have h2 : ⟪V.toEuclideanLin x, y⟫ = V.mulVec x.ofLp ⬝ᵥ y.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, mul_comm]
  rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]

private lemma inner_toEuclideanLin_pos {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < ⟪x, V.toEuclideanLin x⟫ := by
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx (WithLp.ofLp_injective 2 h)
  have h1 : ⟪x, V.toEuclideanLin x⟫ = star x.ofLp ⬝ᵥ V.mulVec x.ofLp := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, star_trivial,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [h1]
  exact hV.dotProduct_mulVec_pos hx'

private lemma inv_toEuclideanLin_ne_zero {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.PosDef) {α : EuclideanSpace ℝ (Fin n)} (hα : α ≠ 0) :
    V⁻¹.toEuclideanLin α ≠ 0 := by
  intro h
  have hpos := mahalanobisForm_pos_of_ne_zero hV hα
  rw [mahalanobisForm_def, h, inner_zero_right] at hpos
  exact lt_irrefl 0 hpos

private lemma diagonal_inv_matrix {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hd i)]
  · simp [hij]

end Helpers

section Section4_2

/-- On `g > 0`, the multivariate Laplace generator `u ↦ exp (-√(2u))` yields the same scaling
function `laplaceScalingFunction` (`\eqnlab{gedpsi1}`). -/
theorem scalingFunction_laplaceGenerator (ν x : ℝ) :
    scalingFunction (fun u ↦ Real.exp (-Real.sqrt (2 * u))) ν x =
      laplaceScalingFunction ν x := by
  rw [scalingFunction_def, laplaceScalingFunction_def]
  have hnum :
      (∫ g in Ioi (0 : ℝ),
          Real.exp (-Real.sqrt (2 * g ^ 2)) * Real.besselI ν (g * x) * g ^ (ν + 1)) =
        ∫ g in Ioi (0 : ℝ),
          Real.exp (-Real.sqrt 2 * g) * Real.besselI ν (g * x) * g ^ (ν + 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun g hg ↦ ?_
    have hg0 : 0 ≤ g := le_of_lt hg
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hg0, neg_mul]
  have hden :
      (∫ g in Ioi (0 : ℝ),
          Real.exp (-Real.sqrt (2 * g ^ 2)) * Real.besselI (ν - 1) (g * x) * g ^ ν) =
        ∫ g in Ioi (0 : ℝ),
          Real.exp (-Real.sqrt 2 * g) * Real.besselI (ν - 1) (g * x) * g ^ ν := by
    refine setIntegral_congr_fun measurableSet_Ioi fun g hg ↦ ?_
    have hg0 : 0 ≤ g := le_of_lt hg
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hg0, neg_mul]
  rw [hnum, hden]

/-- Positivity of the closed-form critical root `laplaceCriticalRoot n Z'` for `0 < Z'`. -/
theorem laplaceCriticalRoot_pos (n : ℕ) {Z' : ℝ} (hZ' : 0 < Z') :
    0 < laplaceCriticalRoot n Z' := by
  rw [laplaceCriticalRoot_def]
  have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlt : ((n : ℝ) + 1) ^ 2 < ((n : ℝ) + 1) ^ 2 + 8 * Z' ^ 2 :=
    (lt_add_iff_pos_right _).mpr (by positivity)
  have hsqrt : (n : ℝ) + 1 < Real.sqrt (((n : ℝ) + 1) ^ 2 + 8 * Z' ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq ha.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  exact div_pos (sub_pos.mpr hsqrt) (by positivity)

/-- Upper bound `laplaceCriticalRoot n Z' < √2` for `0 < Z'`, ensuring convergence of the
Bessel-Laplace scaling integrals. -/
theorem laplaceCriticalRoot_lt_sqrt_two (n : ℕ) {Z' : ℝ} (hZ' : 0 < Z') :
    laplaceCriticalRoot n Z' < Real.sqrt 2 := by
  rw [laplaceCriticalRoot_def, div_lt_iff₀ (by positivity)]
  have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hrhs : 0 < (n : ℝ) + 1 + Real.sqrt 2 * (2 * Z') := by positivity
  suffices h : Real.sqrt (((n : ℝ) + 1) ^ 2 + 8 * Z' ^ 2) <
      (n : ℝ) + 1 + Real.sqrt 2 * (2 * Z') by linarith
  rw [Real.sqrt_lt' hrhs]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hcross : 0 < 4 * Real.sqrt 2 * ((n : ℝ) + 1) * Z' := by positivity
  nlinarith [hsq2, hcross]

/-- Two-sided open-interval bounds `0 < laplaceCriticalRoot n Z' < √2` for `0 < Z'`. -/
theorem laplaceCriticalRoot_bounds (n : ℕ) {Z' : ℝ} (hZ' : 0 < Z') :
    0 < laplaceCriticalRoot n Z' ∧ laplaceCriticalRoot n Z' < Real.sqrt 2 :=
  ⟨laplaceCriticalRoot_pos n hZ', laplaceCriticalRoot_lt_sqrt_two n hZ'⟩

/-- The closed-form critical root solves `x * (1 + n) / (2 - x^2) = Z'` for `0 < Z'`. -/
theorem laplaceCriticalRoot_eq (n : ℕ) {Z' : ℝ} (hZ' : 0 < Z') :
    laplaceCriticalRoot n Z' * ((1 + (n : ℝ)) / (2 - laplaceCriticalRoot n Z' ^ 2)) = Z' := by
  set x := laplaceCriticalRoot n Z'
  have hx0 : 0 < x := laplaceCriticalRoot_pos n hZ'
  have hx2 : x < Real.sqrt 2 := laplaceCriticalRoot_lt_sqrt_two n hZ'
  have h2sub : 0 < 2 - x ^ 2 := by
    have hsq : x ^ 2 < 2 := by
      calc x ^ 2 < Real.sqrt 2 ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hx2
        _ = 2 := Real.sq_sqrt zero_le_two
    linarith
  set s := Real.sqrt (((n : ℝ) + 1) ^ 2 + 8 * Z' ^ 2)
  have hs_sq : s ^ 2 = ((n : ℝ) + 1) ^ 2 + 8 * Z' ^ 2 := Real.sq_sqrt (by positivity)
  have hx_def : x = (s - ((n : ℝ) + 1)) / (2 * Z') := laplaceCriticalRoot_def n Z'
  have hquad : Z' * x ^ 2 + ((n : ℝ) + 1) * x - 2 * Z' = 0 := by
    rw [hx_def]
    field_simp [hZ'.ne']
    linarith [hs_sq]
  rw [mul_div_assoc', div_eq_iff h2sub.ne']
  linarith

/-- Existence of the critical root: for `1 ≤ n`, `S.PosDef`, and `α ≠ 0`,
`laplaceCriticalRoot n (mahalanobisDist S α 0)` satisfies `IsCriticalRoot`. -/
theorem isCriticalRoot_laplaceCriticalRoot {n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {α : EuclideanSpace ℝ (Fin n)}
    (hα : α ≠ 0) :
    IsCriticalRoot (fun u ↦ Real.exp (-Real.sqrt (2 * u))) n S α
      (laplaceCriticalRoot n (mahalanobisDist S α 0)) := by
  have hZ'sq : 0 < mahalanobisDistSq S α 0 := by
    simpa only [mahalanobisDistSq_def, sub_zero] using mahalanobisForm_pos_of_ne_zero hS hα
  have hZ' : 0 < mahalanobisDist S α 0 := by
    rw [mahalanobisDist_def]
    exact Real.sqrt_pos.mpr hZ'sq
  have hx0 := laplaceCriticalRoot_pos n hZ'
  have hx2 := laplaceCriticalRoot_lt_sqrt_two n hZ'
  rw [isCriticalRoot_iff]
  refine ⟨hx0, ?_⟩
  rw [scalingFunction_laplaceGenerator, laplaceScalingFunction_half hn hx0 hx2]
  exact laplaceCriticalRoot_eq n hZ'

/-- Existence and uniqueness of the critical root on all of `ℝ`: for `1 ≤ n`, `S.PosDef`, and
`α ≠ 0`, `IsCriticalRoot` holds if and only if
`x = laplaceCriticalRoot n (mahalanobisDist S α 0)`. -/
theorem isCriticalRoot_iff_eq_laplaceCriticalRoot {n : ℕ} (hn : 1 ≤ n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {α : EuclideanSpace ℝ (Fin n)}
    (hα : α ≠ 0) (x : ℝ) :
    IsCriticalRoot (fun u ↦ Real.exp (-Real.sqrt (2 * u))) n S α x ↔
      x = laplaceCriticalRoot n (mahalanobisDist S α 0) := by
  constructor
  · intro hcrit
    rw [isCriticalRoot_iff] at hcrit
    rcases hcrit with ⟨hx0, heq⟩
    have hZ'sq : 0 < mahalanobisDistSq S α 0 := by
      simpa only [mahalanobisDistSq_def, sub_zero] using mahalanobisForm_pos_of_ne_zero hS hα
    have hZ' : 0 < mahalanobisDist S α 0 := by
      rw [mahalanobisDist_def]
      exact Real.sqrt_pos.mpr hZ'sq
    by_cases hx2 : x < Real.sqrt 2
    · rw [scalingFunction_laplaceGenerator, laplaceScalingFunction_half hn hx0 hx2] at heq
      have h2sub : 0 < 2 - x ^ 2 := by
        have hsq : x ^ 2 < 2 := by
          calc x ^ 2 < Real.sqrt 2 ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hx2
            _ = 2 := Real.sq_sqrt zero_le_two
        linarith
      have hquad : mahalanobisDist S α 0 * x ^ 2 + ((n : ℝ) + 1) * x -
          2 * mahalanobisDist S α 0 = 0 := by
        rw [mul_div_assoc', div_eq_iff h2sub.ne'] at heq
        linarith
      set xHat := laplaceCriticalRoot n (mahalanobisDist S α 0)
      have hxHat0 := laplaceCriticalRoot_pos n hZ'
      have hxHat2 := laplaceCriticalRoot_lt_sqrt_two n hZ'
      have hxHat_eq := laplaceCriticalRoot_eq n hZ'
      have h2subHat : 0 < 2 - xHat ^ 2 := by
        have hsq : xHat ^ 2 < 2 := by
          calc xHat ^ 2 < Real.sqrt 2 ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hxHat2
            _ = 2 := Real.sq_sqrt zero_le_two
        linarith
      have hquadHat : mahalanobisDist S α 0 * xHat ^ 2 + ((n : ℝ) + 1) * xHat -
          2 * mahalanobisDist S α 0 = 0 := by
        rw [mul_div_assoc', div_eq_iff h2subHat.ne'] at hxHat_eq
        linarith
      have hfac :
          (mahalanobisDist S α 0 * (x + xHat) + ((n : ℝ) + 1)) * (x - xHat) = 0 := by
        linarith
      have hpos : 0 < mahalanobisDist S α 0 * (x + xHat) + ((n : ℝ) + 1) := by positivity
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hpos.ne')
    · push Not at hx2
      have hnot := besselLaplace_numerator_not_integrableOn
        (ν := (n : ℝ) / 2) (by linarith [Nat.cast_nonneg (α := ℝ) n]) hx2
      rw [scalingFunction_laplaceGenerator, laplaceScalingFunction_def,
        MeasureTheory.integral_undef hnot] at heq
      simp only [zero_div, mul_zero] at heq
      exact absurd heq.symm hZ'.ne'
  · rintro rfl
    exact isCriticalRoot_laplaceCriticalRoot hn hS hα

/-- Exact multivariate Laplace holding function parameterized by the scaling matrix `S`
(`\eqnlab{mvlexact}`). -/
theorem ellipsoidalHolding_eq_multivariateLaplaceHoldingSigma {n : ℕ} (hn : 1 ≤ n)
    (lam : ℝ) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {α : EuclideanSpace ℝ (Fin n)} (hα : α ≠ 0) :
    ellipsoidalHolding (fun u ↦ Real.exp (-Real.sqrt (2 * u))) lam S α
        (laplaceCriticalRoot n (mahalanobisDist S α 0)) =
      multivariateLaplaceHoldingSigma lam S α := by
  rw [ellipsoidalHolding_def, multivariateLaplaceHoldingSigma_def]
  set Z'Sq := mahalanobisDistSq S α 0
  set Z' := mahalanobisDist S α 0
  have hZ'sq_pos : 0 < Z'Sq := by
    simpa only [Z'Sq, mahalanobisDistSq_def, sub_zero] using mahalanobisForm_pos_of_ne_zero hS hα
  have hZ'_def : Z' = Real.sqrt Z'Sq := mahalanobisDist_def S α 0
  have hZ'_sq : Z' ^ 2 = Z'Sq := by rw [hZ'_def]; exact Real.sq_sqrt hZ'sq_pos.le
  have hZ'_pos : 0 < Z' := by rw [hZ'_def]; exact Real.sqrt_pos.mpr hZ'sq_pos
  have hcrit := isCriticalRoot_laplaceCriticalRoot hn hS hα
  rw [isCriticalRoot_iff] at hcrit
  rcases hcrit with ⟨hx0, hx_eq⟩
  have hpsi_ne :
      scalingFunction (fun u ↦ Real.exp (-Real.sqrt (2 * u))) ((n : ℝ) / 2)
        (laplaceCriticalRoot n Z') ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hx_eq
    exact hZ'_pos.ne' hx_eq.symm
  have hpsi_inv :
      (scalingFunction (fun u ↦ Real.exp (-Real.sqrt (2 * u))) ((n : ℝ) / 2)
        (laplaceCriticalRoot n Z'))⁻¹ = laplaceCriticalRoot n Z' / Z' := by
    rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff hx0.ne']
    linarith [hx_eq]
  have hroot :
      Real.sqrt (((n : ℝ) + 1) ^ 2 + 8 * Z' ^ 2) =
        2 * Real.sqrt ((((n : ℝ) + 1) / 2) ^ 2 + 2 * Z'Sq) := by
    have h4 : ((n : ℝ) + 1) ^ 2 + 8 * Z' ^ 2 =
        4 * ((((n : ℝ) + 1) / 2) ^ 2 + 2 * Z'Sq) := by rw [hZ'_sq]; ring
    rw [h4, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  have hcoeff :
      (lam * scalingFunction (fun u ↦ Real.exp (-Real.sqrt (2 * u))) ((n : ℝ) / 2)
        (laplaceCriticalRoot n Z'))⁻¹ =
        lam⁻¹ * ((Real.sqrt ((((n : ℝ) + 1) / 2) ^ 2 + 2 * Z'Sq) -
          ((n : ℝ) + 1) / 2) / Z'Sq) := by
    rw [mul_inv, hpsi_inv, laplaceCriticalRoot_def, hroot]
    congr 1
    field_simp [hZ'_pos.ne', hZ'sq_pos.ne']
    rw [hZ'_sq]
    ring
  rw [hcoeff]

/-- Positive definiteness of the covariance matrix `V = ((n + 1) / 2) • S` when `S.PosDef`. -/
theorem posDef_cov_of_posDef_sigma {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    ((((n : ℝ) + 1) / 2) • S).PosDef :=
  hS.smul (by positivity)

/-- Rescaling of the squared Mahalanobis distance between scaling matrix `S` and covariance
matrix `V = ((n + 1) / 2) • S` (`\eqnlab{zprimez}`). -/
theorem mahalanobisDistSq_smul_cov {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (r α : EuclideanSpace ℝ (Fin n)) :
    mahalanobisDistSq ((((n : ℝ) + 1) / 2) • S) r α =
      (2 / ((n : ℝ) + 1)) * mahalanobisDistSq S r α := by
  have hc : (((n : ℝ) + 1) / 2 : ℝ) ≠ 0 := by positivity
  rw [mahalanobisDistSq_apply, mahalanobisDistSq_apply, inv_smul_matrix hS hc, map_smul,
    LinearMap.smul_apply, real_inner_smul_right, inv_div]

/-- Rescaling of the unsquared Mahalanobis distance between `S` and `V = ((n + 1) / 2) • S`. -/
theorem mahalanobisDist_smul_cov {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (r α : EuclideanSpace ℝ (Fin n)) :
    mahalanobisDist ((((n : ℝ) + 1) / 2) • S) r α =
      Real.sqrt (2 / ((n : ℝ) + 1)) * mahalanobisDist S r α := by
  rw [mahalanobisDist_def, mahalanobisDist_def, mahalanobisDistSq_smul_cov hS,
    Real.sqrt_mul (by positivity)]

/-- Equivalence of the exact holding functions parameterized by the scaling matrix `S` and by
the covariance matrix `V = ((n + 1) / 2) • S` (`\eqnlab{mvlexact2}`). -/
theorem multivariateLaplaceHoldingSigma_eq_cov {n : ℕ} (lam : ℝ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (α : EuclideanSpace ℝ (Fin n)) :
    multivariateLaplaceHoldingSigma lam S α =
      multivariateLaplaceHoldingCov lam ((((n : ℝ) + 1) / 2) • S) α := by
  by_cases hα : α = 0
  · subst hα
    simp [multivariateLaplaceHoldingSigma_def, multivariateLaplaceHoldingCov_def]
  have hm_pos : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  have hc : (((n : ℝ) + 1) / 2 : ℝ) ≠ 0 := hm_pos.ne'
  have hZ'sq_pos : 0 < mahalanobisDistSq S α 0 := by
    simpa only [mahalanobisDistSq_def, sub_zero] using mahalanobisForm_pos_of_ne_zero hS hα
  have hZsq : mahalanobisDist ((((n : ℝ) + 1) / 2) • S) α 0 ^ 2 =
      (2 / ((n : ℝ) + 1)) * mahalanobisDistSq S α 0 := by
    rw [mahalanobisDist_def, mahalanobisDistSq_smul_cov hS]
    exact Real.sq_sqrt (mul_nonneg (by positivity) hZ'sq_pos.le)
  rw [multivariateLaplaceHoldingSigma_def, multivariateLaplaceHoldingCov_def]
  dsimp only
  rw [exactOmega_def, inv_smul_matrix hS hc, map_smul, LinearMap.smul_apply, smul_smul, inv_div,
    hZsq]
  congr 1
  set m := ((n : ℝ) + 1) / 2
  set Z'Sq := mahalanobisDistSq S α 0
  have h4 : 1 + 4 * (2 / ((n : ℝ) + 1) * Z'Sq) / ((n : ℝ) + 1) =
      (m ^ 2 + 2 * Z'Sq) / m ^ 2 := by
    dsimp [m]; field_simp [hm_pos.ne']; ring
  have hsqrt : Real.sqrt ((m ^ 2 + 2 * Z'Sq) / m ^ 2) =
      Real.sqrt (m ^ 2 + 2 * Z'Sq) / m := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hm_pos.le]
  have hden : 2 * (2 / ((n : ℝ) + 1) * Z'Sq) / ((n : ℝ) + 1) = Z'Sq / m ^ 2 := by
    dsimp [m]; field_simp [hm_pos.ne']
  rw [h4, hsqrt, hden]
  field_simp [hm_pos.ne', hZ'sq_pos.ne']
  dsimp [m]
  ring

/-- Totalized value `exactOmega n 0 = 0` (`\eqnlab{omegaexact}` at `Z = 0`). -/
theorem exactOmega_zero (n : ℕ) : exactOmega n 0 = 0 := by
  simp [exactOmega_def]

/-- Even symmetry `exactOmega n (-Z) = exactOmega n Z` (`\eqnlab{omegaexact}`). -/
theorem exactOmega_even (n : ℕ) (Z : ℝ) : exactOmega n (-Z) = exactOmega n Z := by
  simp [exactOmega_def]

/-- Rationalized representation `exactOmega n Z = 4 / (√(1 + 4 Z^2 / (n + 1)) + 1)` for `Z ≠ 0`
(`\eqnlab{omegaexact}`). -/
theorem exactOmega_eq_div_add_one {n : ℕ} {Z : ℝ} (hZ : Z ≠ 0) :
    exactOmega n Z = 4 / (Real.sqrt (1 + 4 * Z ^ 2 / ((n : ℝ) + 1)) + 1) := by
  rw [exactOmega_def]
  set s := Real.sqrt (1 + 4 * Z ^ 2 / ((n : ℝ) + 1))
  have hs_nonneg : 0 ≤ 1 + 4 * Z ^ 2 / ((n : ℝ) + 1) := by positivity
  have hs_sq : s ^ 2 = 1 + 4 * Z ^ 2 / ((n : ℝ) + 1) := Real.sq_sqrt hs_nonneg
  have hconj : (s - 1) * (s + 1) = 4 * Z ^ 2 / ((n : ℝ) + 1) := by
    calc (s - 1) * (s + 1) = s ^ 2 - 1 := by ring
      _ = 4 * Z ^ 2 / ((n : ℝ) + 1) := by rw [hs_sq]; ring
  have hs_pos : 0 < s + 1 := by positivity
  have hden : 2 * Z ^ 2 / ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [div_eq_div_iff hden hs_pos.ne']
  calc 2 * (s - 1) * (s + 1) = 2 * ((s - 1) * (s + 1)) := by ring
    _ = 2 * (4 * Z ^ 2 / ((n : ℝ) + 1)) := by rw [hconj]
    _ = 4 * (2 * Z ^ 2 / ((n : ℝ) + 1)) := by ring

/-- Strict positivity `0 < exactOmega n Z` whenever `Z ≠ 0`. -/
theorem exactOmega_pos {n : ℕ} {Z : ℝ} (hZ : Z ≠ 0) : 0 < exactOmega n Z := by
  rw [exactOmega_eq_div_add_one hZ]
  positivity

/-- Uniform strict upper bound `exactOmega n Z < 2` for all `n` and `Z`. -/
theorem exactOmega_lt_two (n : ℕ) (Z : ℝ) : exactOmega n Z < 2 := by
  by_cases hZ : Z = 0
  · subst hZ; rw [exactOmega_zero]; norm_num
  · rw [exactOmega_eq_div_add_one hZ]
    have hgt1 : 1 < Real.sqrt (1 + 4 * Z ^ 2 / ((n : ℝ) + 1)) := by
      conv_lhs => rw [← Real.sqrt_one]
      refine Real.sqrt_lt_sqrt zero_le_one ?_
      have hpos : 0 < 4 * Z ^ 2 / ((n : ℝ) + 1) := by positivity
      linarith
    rw [div_lt_iff₀ (by linarith)]
    linarith

/-- `exactOmega n` is strictly decreasing on `(0, ∞)`. -/
theorem exactOmega_strictAntiOn_Ioi (n : ℕ) : StrictAntiOn (exactOmega n) (Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hy0 : y ≠ 0 := ne_of_gt hy
  rw [exactOmega_eq_div_add_one hx0, exactOmega_eq_div_add_one hy0]
  have hxsq : x ^ 2 < y ^ 2 := sq_lt_sq' (by linarith [mem_Ioi.mp hx]) hxy
  have harg : 1 + 4 * x ^ 2 / ((n : ℝ) + 1) < 1 + 4 * y ^ 2 / ((n : ℝ) + 1) := by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    linarith [div_lt_div_of_pos_right (by linarith : 4 * x ^ 2 < 4 * y ^ 2) hn1]
  have hsqrt : Real.sqrt (1 + 4 * x ^ 2 / ((n : ℝ) + 1)) <
      Real.sqrt (1 + 4 * y ^ 2 / ((n : ℝ) + 1)) :=
    Real.sqrt_lt_sqrt (by positivity) harg
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)

/-- Punctured limit `\lim_{Z \to 0} \Omega_n(Z) = 2`. -/
theorem tendsto_exactOmega_zero (n : ℕ) : Tendsto (exactOmega n) (𝓝[≠] 0) (𝓝 2) := by
  have hev : exactOmega n =ᶠ[𝓝[≠] 0]
      fun Z ↦ 4 / (Real.sqrt (1 + 4 * Z ^ 2 / ((n : ℝ) + 1)) + 1) := by
    filter_upwards [self_mem_nhdsWithin] with Z hZ
    exact exactOmega_eq_div_add_one hZ
  refine Tendsto.congr' hev.symm ?_
  have hcont : Continuous fun Z : ℝ ↦
      4 / (Real.sqrt (1 + 4 * Z ^ 2 / ((n : ℝ) + 1)) + 1) := by
    refine continuous_const.div ?_ fun Z ↦ by positivity
    exact (Continuous.sqrt (by fun_prop)).add continuous_const
  have h0 : 4 / (Real.sqrt (1 + 4 * (0 : ℝ) ^ 2 / ((n : ℝ) + 1)) + 1) = 2 := by norm_num
  rw [← h0]
  exact (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

end Section4_2

section Section4_3

private lemma conjecturedOmega_eq_div_add_one {Z : ℝ} (hZ : Z ≠ 0) :
    conjecturedOmega Z = 2 / (Real.sqrt (1 + Z ^ 2) + 1) := by
  rw [conjecturedOmega_def]
  set s := Real.sqrt (1 + Z ^ 2)
  have hs_sq : s ^ 2 = 1 + Z ^ 2 := Real.sq_sqrt (by positivity)
  have hconj : (s - 1) * (s + 1) = Z ^ 2 := by linarith [hs_sq]
  have hs_pos : 0 < s + 1 := by positivity
  rw [div_eq_div_iff (pow_ne_zero 2 hZ) hs_pos.ne']
  calc 2 * (s - 1) * (s + 1) = 2 * ((s - 1) * (s + 1)) := by ring
    _ = 2 * Z ^ 2 := by rw [hconj]

/-- Univariate relation between `\Omega_1(Z)` and the conjectured `\Omega(\sqrt{2} Z)`, reflecting
the `\sqrt{2}` variance rescaling. -/
theorem exactOmega_one (Z : ℝ) :
    exactOmega 1 Z = 2 * conjecturedOmega (Real.sqrt 2 * Z) := by
  rw [exactOmega_def, conjecturedOmega_def]
  have h2 : (Real.sqrt 2 * Z) ^ 2 = 2 * Z ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
  have h1 : 1 + 4 * Z ^ 2 / (((1 : ℕ) : ℝ) + 1) = 1 + 2 * Z ^ 2 := by
    norm_num; ring
  have hden : 2 * Z ^ 2 / (((1 : ℕ) : ℝ) + 1) = Z ^ 2 := by norm_num
  rw [h2, h1, hden]
  ring

/-- For every `n : ℕ` and `Z ≠ 0`, `conjecturedOmega Z < exactOmega n Z`. -/
theorem conjecturedOmega_lt_exactOmega {n : ℕ} {Z : ℝ} (hZ : Z ≠ 0) :
    conjecturedOmega Z < exactOmega n Z := by
  rw [conjecturedOmega_eq_div_add_one hZ, exactOmega_eq_div_add_one hZ]
  have h4div : 4 * Z ^ 2 / ((n : ℝ) + 1) ≤ 4 * Z ^ 2 :=
    div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hlt : 1 + 4 * Z ^ 2 / ((n : ℝ) + 1) < (2 * Real.sqrt (1 + Z ^ 2) + 1) ^ 2 := by
    have hs_sq : Real.sqrt (1 + Z ^ 2) ^ 2 = 1 + Z ^ 2 := Real.sq_sqrt (by positivity)
    have hsqrt_gt1 : 1 < Real.sqrt (1 + Z ^ 2) := by
      conv_lhs => rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one ((lt_add_iff_pos_right 1).mpr (sq_pos_of_ne_zero hZ))
    nlinarith [hs_sq, hsqrt_gt1, h4div]
  have hsqrt_lt : Real.sqrt (1 + 4 * Z ^ 2 / ((n : ℝ) + 1)) < 2 * Real.sqrt (1 + Z ^ 2) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    exact hlt
  have hden_lt : Real.sqrt (1 + 4 * Z ^ 2 / ((n : ℝ) + 1)) + 1 <
      2 * (Real.sqrt (1 + Z ^ 2) + 1) := by linarith
  have hrec := (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    (by linarith : 2 * (Real.sqrt (1 + 4 * Z ^ 2 / ((n : ℝ) + 1)) + 1) <
      4 * (Real.sqrt (1 + Z ^ 2) + 1))
  exact hrec

/-- Even after correcting for the `\sqrt{2}` variance parameterization,
`2 * conjecturedOmega (√2 Z) < exactOmega n Z` whenever `2 ≤ n` and `Z ≠ 0`. -/
theorem two_mul_conjecturedOmega_lt_exactOmega {n : ℕ} (hn : 2 ≤ n) {Z : ℝ} (hZ : Z ≠ 0) :
    2 * conjecturedOmega (Real.sqrt 2 * Z) < exactOmega n Z := by
  have hZ2 : Real.sqrt 2 * Z ≠ 0 := mul_ne_zero (by positivity) hZ
  rw [conjecturedOmega_eq_div_add_one hZ2, exactOmega_eq_div_add_one hZ]
  have hsq : (Real.sqrt 2 * Z) ^ 2 = 2 * Z ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
  rw [hsq, show 2 * (2 / (Real.sqrt (1 + 2 * Z ^ 2) + 1)) =
      4 / (Real.sqrt (1 + 2 * Z ^ 2) + 1) by ring]
  have hn3 : (3 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hdiv : 4 * Z ^ 2 / ((n : ℝ) + 1) < 2 * Z ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_ne_zero hZ, hn3]
  have hsqrt : Real.sqrt (1 + 4 * Z ^ 2 / ((n : ℝ) + 1)) < Real.sqrt (1 + 2 * Z ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)

/-- Univariate specialization (`n = 1`) of `multivariateLaplaceHoldingCov` recovers
`univariateLaplaceHolding` at rescaled scale parameter `\sigma / \sqrt{2}`. -/
theorem multivariateLaplaceHoldingCov_fin_one (lam : ℝ) {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    multivariateLaplaceHoldingCov lam (Matrix.diagonal (fun _ : Fin 1 ↦ σ ^ 2))
        (WithLp.toLp 2 (fun _ ↦ a)) 0 =
      univariateLaplaceHolding lam a (σ / Real.sqrt 2) := by
  set V : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ σ ^ 2)
  set α : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ a)
  have hVinv : V⁻¹ = Matrix.diagonal (fun _ ↦ (σ ^ 2)⁻¹) :=
    diagonal_inv_matrix fun _ ↦ pow_ne_zero 2 hσ.ne'
  have hlin : V⁻¹.toEuclideanLin α 0 = a / σ ^ 2 := by
    simp [V, hVinv, Matrix.toLpLin_apply, div_eq_inv_mul, α]
  have hZsq : mahalanobisDistSq V α 0 = a ^ 2 / σ ^ 2 := by
    rw [mahalanobisDistSq_apply, sub_zero, PiLp.inner_apply, Fin.sum_univ_one,
      RCLike.inner_apply, conj_trivial, hlin]
    simp [α]
    ring
  have hZ : mahalanobisDist V α 0 = |a| / σ := by
    rw [mahalanobisDist_def, hZsq, Real.sqrt_div (sq_nonneg a), Real.sqrt_sq_eq_abs,
      Real.sqrt_sq hσ.le]
  by_cases ha : a = 0
  · subst ha
    rw [multivariateLaplaceHoldingCov_def, univariateLaplaceHolding_def]
    dsimp only
    rw [PiLp.smul_apply, smul_eq_mul, hlin, zero_div, mul_zero, zero_pow two_ne_zero, zero_div,
      add_zero, Real.sqrt_one, sub_self, zero_div]
  rw [multivariateLaplaceHoldingCov_def, univariateLaplaceHolding_def]
  simp only [PiLp.smul_apply, smul_eq_mul, hlin, hZ]
  rw [exactOmega_def]
  have harg : 1 + 4 * (|a| / σ) ^ 2 / ((1 : ℕ) + 1 : ℝ) = 1 + a ^ 2 / (σ / Real.sqrt 2) ^ 2 := by
    rw [div_pow, sq_abs, div_pow, Real.sq_sqrt zero_le_two]
    push_cast
    field_simp [hσ.ne']
    ring
  have hden : 2 * (|a| / σ) ^ 2 / ((1 : ℕ) + 1 : ℝ) = a ^ 2 / σ ^ 2 := by
    rw [div_pow, sq_abs]; push_cast; ring
  rw [harg, hden]
  field_simp [hσ.ne', ha]

/-- The prior conjectured multivariate holding at `n = 1` recovers `univariateLaplaceHolding` at
conventional scale `\sigma` (`\eqnlab{laplaceconj}`, `\eqnlab{mvlconj}`). -/
theorem conjecturedMultivariateHolding_fin_one (lam : ℝ) {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    conjecturedMultivariateHolding lam (Matrix.diagonal (fun _ : Fin 1 ↦ σ ^ 2))
        (WithLp.toLp 2 (fun _ ↦ a)) 0 =
      univariateLaplaceHolding lam a σ := by
  set V : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ σ ^ 2)
  set α : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ a)
  have hVinv : V⁻¹ = Matrix.diagonal (fun _ ↦ (σ ^ 2)⁻¹) :=
    diagonal_inv_matrix fun _ ↦ pow_ne_zero 2 hσ.ne'
  have hlin : V⁻¹.toEuclideanLin α 0 = a / σ ^ 2 := by
    simp [V, hVinv, Matrix.toLpLin_apply, div_eq_inv_mul, α]
  have hZsq : mahalanobisDistSq V α 0 = a ^ 2 / σ ^ 2 := by
    rw [mahalanobisDistSq_apply, sub_zero, PiLp.inner_apply, Fin.sum_univ_one,
      RCLike.inner_apply, conj_trivial, hlin]
    simp [α]
    ring
  have hZ : mahalanobisDist V α 0 = |a| / σ := by
    rw [mahalanobisDist_def, hZsq, Real.sqrt_div (sq_nonneg a), Real.sqrt_sq_eq_abs,
      Real.sqrt_sq hσ.le]
  by_cases ha : a = 0
  · subst ha
    rw [conjecturedMultivariateHolding_def, univariateLaplaceHolding_def]
    dsimp only
    rw [PiLp.smul_apply, smul_eq_mul, hlin, zero_div, mul_zero, zero_pow two_ne_zero, zero_div,
      add_zero, Real.sqrt_one, sub_self, zero_div]
  rw [conjecturedMultivariateHolding_def, univariateLaplaceHolding_def]
  simp only [PiLp.smul_apply, smul_eq_mul, hlin, hZ, conjecturedOmega_def]
  rw [div_pow, sq_abs]
  field_simp [hσ.ne', ha]

/-- Exact `n = 1` specialization of `multivariateLaplacePDF` gives the variance-`\sigma^2`
univariate Laplace density `1 / (\sqrt{2}\sigma) exp(-\sqrt{2}|r - \alpha|/\sigma)`, matching
`univariateLaplacePDF a (\sigma / \sqrt{2}) r`. -/
theorem multivariateLaplacePDF_fin_one {σ : ℝ} (hσ : 0 < σ) (a r : ℝ) :
    multivariateLaplacePDF (Matrix.diagonal (fun _ : Fin 1 ↦ σ ^ 2))
        (WithLp.toLp 2 (fun _ ↦ a)) (WithLp.toLp 2 (fun _ ↦ r)) =
      (1 / (Real.sqrt 2 * σ)) * Real.exp (-Real.sqrt 2 * |r - a| / σ) ∧
      multivariateLaplacePDF (Matrix.diagonal (fun _ : Fin 1 ↦ σ ^ 2))
          (WithLp.toLp 2 (fun _ ↦ a)) (WithLp.toLp 2 (fun _ ↦ r)) =
        univariateLaplacePDF a (σ / Real.sqrt 2) r := by
  set S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ σ ^ 2)
  have hSinv : S⁻¹ = Matrix.diagonal (fun _ ↦ (σ ^ 2)⁻¹) :=
    diagonal_inv_matrix fun _ ↦ pow_ne_zero 2 hσ.ne'
  have hdet : S.det = σ ^ 2 := by simp [S]
  have hmah : mahalanobisDistSq S (WithLp.toLp 2 (fun _ ↦ r)) (WithLp.toLp 2 (fun _ ↦ a)) =
      (r - a) ^ 2 / σ ^ 2 := by
    rw [mahalanobisDistSq_apply, PiLp.inner_apply, Fin.sum_univ_one]
    simp [RCLike.inner_apply, S, hSinv, Matrix.toLpLin_apply]
    ring
  have hgam : Real.Gamma (1 + (1 : ℝ) / 2) / Real.Gamma (1 + (1 : ℝ)) =
      Real.sqrt Real.pi / 2 := by
    have h12 : Real.Gamma (1 + (1 : ℝ) / 2) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
      rw [add_comm]
      exact Real.Gamma_add_one (by norm_num)
    have hgam2 : Real.Gamma (1 + (1 : ℝ)) = 1 := by norm_num
    rw [h12, hgam2, Real.Gamma_one_half_eq, div_one]
    ring
  have hpre : Real.sqrt ((2 : ℝ) ^ 1 / (Real.pi ^ 1 * S.det)) *
      (Real.Gamma (1 + (1 : ℝ) / 2) / Real.Gamma (1 + (1 : ℝ))) = 1 / (Real.sqrt 2 * σ) := by
    rw [pow_one, pow_one, hdet, hgam, Real.sqrt_div (by positivity),
      Real.sqrt_mul Real.pi_nonneg, Real.sqrt_sq hσ.le]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    field_simp [hpi, hσ.ne']
    linarith [hsq2]
  have hexp : Real.sqrt (2 * ((r - a) ^ 2 / σ ^ 2)) = Real.sqrt 2 * |r - a| / σ := by
    rw [show 2 * ((r - a) ^ 2 / σ ^ 2) = 2 * ((r - a) / σ) ^ 2 by ring,
      Real.sqrt_mul zero_le_two, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hσ]
    ring
  have hpdf :
      multivariateLaplacePDF S (WithLp.toLp 2 (fun _ ↦ a)) (WithLp.toLp 2 (fun _ ↦ r)) =
        (1 / (Real.sqrt 2 * σ)) * Real.exp (-Real.sqrt 2 * |r - a| / σ) := by
    rw [multivariateLaplacePDF_def]
    push_cast
    rw [hpre, hmah, hexp, show -(Real.sqrt 2 * |r - a| / σ) = -Real.sqrt 2 * |r - a| / σ by ring]
  refine ⟨hpdf, ?_⟩
  rw [hpdf, univariateLaplacePDF_def,
    TauCeti.Probability.laplacePDFReal_of_pos (div_pos hσ (by positivity))]
  have hcoeff : (2 * (σ / Real.sqrt 2))⁻¹ = 1 / (Real.sqrt 2 * σ) := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp [hσ.ne']
    linarith [hsq2]
  have harg : -|r - a| / (σ / Real.sqrt 2) = -Real.sqrt 2 * |r - a| / σ := by
    rw [div_div_eq_mul_div]
    ring
  rw [hcoeff, harg]

/-- The univariate limit density `univariateLaplacePDF a (\sigma / \sqrt{2})` has variance
`\sigma^2`, whereas the conventional scale `\sigma` Laplace law has variance `2\sigma^2`. -/
theorem variance_univariate_laplace_rescaled {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    variance id (TauCeti.Probability.laplaceMeasure a (σ / Real.sqrt 2)) = σ ^ 2 ∧
      variance id (TauCeti.Probability.laplaceMeasure a σ) = 2 * σ ^ 2 := by
  have hb : 0 < σ / Real.sqrt 2 := div_pos hσ (by positivity)
  refine ⟨?_, TauCeti.Probability.variance_id_laplaceMeasure hσ a⟩
  rw [TauCeti.Probability.variance_id_laplaceMeasure hb a, div_pow, Real.sq_sqrt zero_le_two]
  ring

/-- The exact multivariate Laplace holding differs from the unconverted conjectured holding
whenever `V.PosDef`, `α ≠ 0`, and `lam ≠ 0`. -/
theorem multivariateLaplaceHoldingCov_ne_conjectured {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef) {α : EuclideanSpace ℝ (Fin n)} (hα : α ≠ 0) :
    multivariateLaplaceHoldingCov lam V α ≠ conjecturedMultivariateHolding lam V α := by
  rw [multivariateLaplaceHoldingCov_def, conjecturedMultivariateHolding_def]
  have hv : V⁻¹.toEuclideanLin α ≠ 0 := inv_toEuclideanLin_ne_zero hV hα
  intro heq
  have hscal := smul_left_injective ℝ hv heq
  have hZsq : 0 < mahalanobisDistSq V α 0 := by
    simpa only [mahalanobisDistSq_def, sub_zero] using mahalanobisForm_pos_of_ne_zero hV hα
  have hZ : mahalanobisDist V α 0 ≠ 0 := by
    rw [mahalanobisDist_def]
    exact (Real.sqrt_pos.mpr hZsq).ne'
  have h2lam : (2 * lam)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero hlam)
  have homega := mul_left_cancel₀ h2lam hscal
  exact (conjecturedOmega_lt_exactOmega hZ).ne' homega

/-- Dimensionality divergence for `2 ≤ n`: even after rescaling the conjectured `\Omega` by the
`\sqrt{2}` variance convention, the exact holding differs from the conjectured holding whenever
`V.PosDef`, `α ≠ 0`, and `lam ≠ 0`. -/
theorem multivariateLaplaceHoldingCov_ne_rescaled_conjectured {n : ℕ} (hn : 2 ≤ n)
    {lam : ℝ} (hlam : lam ≠ 0) {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef)
    {α : EuclideanSpace ℝ (Fin n)} (hα : α ≠ 0) :
    multivariateLaplaceHoldingCov lam V α ≠
      ((2 * lam)⁻¹ * (2 * conjecturedOmega (Real.sqrt 2 * mahalanobisDist V α 0))) •
        V⁻¹.toEuclideanLin α := by
  rw [multivariateLaplaceHoldingCov_def]
  have hv : V⁻¹.toEuclideanLin α ≠ 0 := inv_toEuclideanLin_ne_zero hV hα
  intro heq
  have hscal := smul_left_injective ℝ hv heq
  have hZsq : 0 < mahalanobisDistSq V α 0 := by
    simpa only [mahalanobisDistSq_def, sub_zero] using mahalanobisForm_pos_of_ne_zero hV hα
  have hZ : mahalanobisDist V α 0 ≠ 0 := by
    rw [mahalanobisDist_def]
    exact (Real.sqrt_pos.mpr hZsq).ne'
  have h2lam : (2 * lam)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero hlam)
  have homega := mul_left_cancel₀ h2lam hscal
  exact (two_mul_conjecturedOmega_lt_exactOmega hn hZ).ne' homega

end Section4_3

section Section4_4

private lemma tendsto_nat_div_nat_add_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have hev : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) =ᶠ[atTop]
      fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) := by
    refine Eventually.of_forall fun n ↦ ?_
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn]
    ring
  refine Tendsto.congr' hev.symm ?_
  have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  convert (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden) using 1
  norm_num

/-- Diffusion of down-weighting with dimension: for `Z ≠ 0`, `exactOmega n Z` is strictly
increasing in the portfolio size `n`. -/
theorem exactOmega_strictMono_dim {Z : ℝ} (hZ : Z ≠ 0) {m n : ℕ} (hmn : m < n) :
    exactOmega m Z < exactOmega n Z := by
  rw [exactOmega_eq_div_add_one hZ, exactOmega_eq_div_add_one hZ]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hmn_cast : (m : ℝ) + 1 < (n : ℝ) + 1 := by
    have : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    linarith
  have hdiv : 4 * Z ^ 2 / ((n : ℝ) + 1) < 4 * Z ^ 2 / ((m : ℝ) + 1) :=
    div_lt_div_of_pos_left (by positivity) hm1 hmn_cast
  have hsqrt : Real.sqrt (1 + 4 * Z ^ 2 / ((n : ℝ) + 1)) <
      Real.sqrt (1 + 4 * Z ^ 2 / ((m : ℝ) + 1)) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)

/-- Unconditional large-portfolio limit `\lim_{n \to \infty} \Omega_n(Z) = 2` for fixed `Z ≠ 0`.
-/
theorem tendsto_exactOmega_atTop_const {Z : ℝ} (hZ : Z ≠ 0) :
    Tendsto (fun n : ℕ ↦ exactOmega n Z) atTop (𝓝 2) := by
  have heq : (fun n : ℕ ↦ exactOmega n Z) =
      fun n : ℕ ↦ 4 / (Real.sqrt (1 + 4 * Z ^ 2 / ((n : ℝ) + 1)) + 1) :=
    funext fun n ↦ exactOmega_eq_div_add_one hZ
  rw [heq]
  have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hfrac : Tendsto (fun n : ℕ ↦ 4 * Z ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := 4 * Z ^ 2)).div_atTop hden
  have harg : Tendsto (fun n : ℕ ↦ 1 + 4 * Z ^ 2 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hfrac
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (1 + 4 * Z ^ 2 / ((n : ℝ) + 1)) + 1) atTop
      (𝓝 2) := by
    convert harg.sqrt.add (tendsto_const_nhds (x := (1 : ℝ))) using 1
    norm_num
  convert (tendsto_const_nhds (x := (4 : ℝ))).div hsqrt (by norm_num) using 1
  norm_num

/-- Large-portfolio limit along `Z_n = \sqrt{n}`: `\lim_{n \to \infty} \Omega_n(\sqrt{n}) =
\sqrt{5} - 1`. -/
theorem tendsto_exactOmega_sqrt_nat :
    Tendsto (fun n : ℕ ↦ exactOmega n (Real.sqrt n)) atTop (𝓝 (Real.sqrt 5 - 1)) := by
  have hev : (fun n : ℕ ↦ exactOmega n (Real.sqrt n)) =ᶠ[atTop]
      fun n : ℕ ↦ 4 / (Real.sqrt (1 + 4 * ((n : ℝ) / ((n : ℝ) + 1))) + 1) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hZ : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnpos).ne'
    rw [exactOmega_eq_div_add_one hZ, Real.sq_sqrt hnpos.le]
    ring_nf
  refine Tendsto.congr' hev.symm ?_
  have harg : Tendsto (fun n : ℕ ↦ 1 + 4 * ((n : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 5) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (4 : ℝ))).mul tendsto_nat_div_nat_add_one) using 1
    norm_num
  have hden : Tendsto (fun n : ℕ ↦ Real.sqrt (1 + 4 * ((n : ℝ) / ((n : ℝ) + 1))) + 1) atTop
      (𝓝 (Real.sqrt 5 + 1)) :=
    harg.sqrt.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hval : (4 : ℝ) / (Real.sqrt 5 + 1) = Real.sqrt 5 - 1 := by
    rw [div_eq_iff (by positivity)]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linarith [hsq5]
  rw [← hval]
  convert (tendsto_const_nhds (x := (4 : ℝ))).div hden (by positivity) using 1

/-- Normalized large-portfolio limit `\lim_{n \to \infty} \Omega_n(\sqrt{n}) / 2 = \varphi^{-1}`
in terms of the golden ratio (`\eqnlab{golden}`). -/
theorem tendsto_exactOmega_sqrt_nat_div_two :
    Tendsto (fun n : ℕ ↦ exactOmega n (Real.sqrt n) / 2) atTop (𝓝 Real.goldenRatio⁻¹) := by
  have hlim := tendsto_exactOmega_sqrt_nat.div_const 2
  have hphi : (Real.sqrt 5 - 1) / 2 = Real.goldenRatio⁻¹ := by
    rw [Real.inv_goldenRatio, Real.goldenConj]
    ring
  rwa [hphi] at hlim

/-- General large-portfolio scaling limit `\lim_{n \to \infty} \Omega_n(\zeta \sqrt{n}) =
(\sqrt{1 + 4\zeta^2} - 1) / \zeta^2` for `\zeta ≠ 0`. -/
theorem tendsto_exactOmega_mul_sqrt_nat {ζ : ℝ} (hζ : ζ ≠ 0) :
    Tendsto (fun n : ℕ ↦ exactOmega n (ζ * Real.sqrt n)) atTop
      (𝓝 ((Real.sqrt (1 + 4 * ζ ^ 2) - 1) / ζ ^ 2)) := by
  have hev : (fun n : ℕ ↦ exactOmega n (ζ * Real.sqrt n)) =ᶠ[atTop]
      fun n : ℕ ↦ 4 / (Real.sqrt (1 + 4 * ζ ^ 2 * ((n : ℝ) / ((n : ℝ) + 1))) + 1) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hZ : ζ * Real.sqrt n ≠ 0 := mul_ne_zero hζ (Real.sqrt_pos.mpr hnpos).ne'
    rw [exactOmega_eq_div_add_one hZ, mul_pow, Real.sq_sqrt hnpos.le]
    ring_nf
  refine Tendsto.congr' hev.symm ?_
  have harg : Tendsto (fun n : ℕ ↦ 1 + 4 * ζ ^ 2 * ((n : ℝ) / ((n : ℝ) + 1))) atTop
      (𝓝 (1 + 4 * ζ ^ 2)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := 4 * ζ ^ 2)).mul tendsto_nat_div_nat_add_one)
  have hden : Tendsto (fun n : ℕ ↦ Real.sqrt (1 + 4 * ζ ^ 2 * ((n : ℝ) / ((n : ℝ) + 1))) + 1)
      atTop (𝓝 (Real.sqrt (1 + 4 * ζ ^ 2) + 1)) :=
    harg.sqrt.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hval : (4 : ℝ) / (Real.sqrt (1 + 4 * ζ ^ 2) + 1) =
      (Real.sqrt (1 + 4 * ζ ^ 2) - 1) / ζ ^ 2 := by
    rw [div_eq_div_iff (by positivity) (pow_ne_zero 2 hζ)]
    have hsq : Real.sqrt (1 + 4 * ζ ^ 2) ^ 2 = 1 + 4 * ζ ^ 2 := Real.sq_sqrt (by positivity)
    linarith [hsq]
  rw [← hval]
  convert (tendsto_const_nhds (x := (4 : ℝ))).div hden (by positivity) using 1

end Section4_4

section Section4_5

/-- Reduced one-variable large-`u` limit (`u = Z^2 / (n + 1) \to \infty`) for the asymptotic
ratio of `exactOmega`. -/
theorem tendsto_exactOmega_reduced_div_atTop :
    Tendsto (fun u : ℝ ↦ (2 * (Real.sqrt (1 + 4 * u) - 1) / (2 * u)) / (2 / Real.sqrt u))
      atTop (𝓝 1) := by
  have hev :
      (fun u : ℝ ↦ (2 * (Real.sqrt (1 + 4 * u) - 1) / (2 * u)) / (2 / Real.sqrt u)) =ᶠ[atTop]
        fun u : ℝ ↦ 2 / (Real.sqrt (u⁻¹ + 4) + Real.sqrt u⁻¹) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu_pos : 0 < u := by linarith
    have h1 : 2 * (Real.sqrt (1 + 4 * u) - 1) / (2 * u) =
        4 / (Real.sqrt (1 + 4 * u) + 1) := by
      have hsq : Real.sqrt (1 + 4 * u) ^ 2 = 1 + 4 * u := Real.sq_sqrt (by positivity)
      rw [div_eq_div_iff (by positivity) (by positivity)]
      calc 2 * (Real.sqrt (1 + 4 * u) - 1) * (Real.sqrt (1 + 4 * u) + 1)
          = 2 * (Real.sqrt (1 + 4 * u) ^ 2 - 1) := by ring
        _ = 4 * (2 * u) := by rw [hsq]; ring
    have h2 : Real.sqrt (1 + 4 * u) = Real.sqrt u * Real.sqrt (u⁻¹ + 4) := by
      rw [← Real.sqrt_mul hu_pos.le, show u * (u⁻¹ + 4) = 1 + 4 * u by field_simp [hu_pos.ne']]
    have h3 : (1 : ℝ) = Real.sqrt u * Real.sqrt u⁻¹ := by
      rw [← Real.sqrt_mul hu_pos.le, mul_inv_cancel₀ hu_pos.ne', Real.sqrt_one]
    have hsqrt_u : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
    have hden' : Real.sqrt (u⁻¹ + 4) + Real.sqrt u⁻¹ ≠ 0 := by positivity
    rw [h1, h2, h3]
    field_simp [hsqrt_u, hden']
    ring
  refine Tendsto.congr' hev.symm ?_
  have hinv : Tendsto (fun u : ℝ ↦ u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have harg : Tendsto (fun u : ℝ ↦ Real.sqrt (u⁻¹ + 4) + Real.sqrt u⁻¹) atTop
      (𝓝 (Real.sqrt (0 + 4) + Real.sqrt 0)) :=
    ((hinv.add (tendsto_const_nhds (x := (4 : ℝ)))).sqrt).add hinv.sqrt
  have hlim_val : Real.sqrt (0 + 4) + Real.sqrt 0 = 2 := by
    rw [zero_add, Real.sqrt_zero, add_zero, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  rw [hlim_val] at harg
  convert (tendsto_const_nhds (x := (2 : ℝ))).div harg (by norm_num) using 1
  norm_num

/-- Joint asymptotic equivalence `\Omega_n(Z_t) \sim 2 / (|Z_t| / \sqrt{n + 1})` along
`Z_t^2 / (n + 1) \to \infty`. -/
theorem exactOmega_isEquivalent_joint :
    Asymptotics.IsEquivalent
      (Filter.comap (fun p : ℕ × ℝ ↦ p.2 ^ 2 / ((p.1 : ℝ) + 1)) atTop)
      (fun p : ℕ × ℝ ↦ exactOmega p.1 p.2)
      (fun p : ℕ × ℝ ↦ 2 / (|p.2| / Real.sqrt ((p.1 : ℝ) + 1))) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  set F := Filter.comap (fun p : ℕ × ℝ ↦ p.2 ^ 2 / ((p.1 : ℝ) + 1)) atTop
  have hcomp : Tendsto
      (fun p : ℕ × ℝ ↦
        (2 * (Real.sqrt (1 + 4 * (p.2 ^ 2 / ((p.1 : ℝ) + 1))) - 1) /
            (2 * (p.2 ^ 2 / ((p.1 : ℝ) + 1)))) /
          (2 / Real.sqrt (p.2 ^ 2 / ((p.1 : ℝ) + 1))))
      F (𝓝 1) :=
    tendsto_exactOmega_reduced_div_atTop.comp tendsto_comap
  refine hcomp.congr' ?_
  have hev : ∀ᶠ p : ℕ × ℝ in F, 1 ≤ p.2 ^ 2 / ((p.1 : ℝ) + 1) :=
    (tendsto_comap : Tendsto _ F atTop).eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hev] with p _
  have hsqrt_eq : Real.sqrt (p.2 ^ 2 / ((p.1 : ℝ) + 1)) =
      |p.2| / Real.sqrt ((p.1 : ℝ) + 1) := by
    rw [Real.sqrt_div (sq_nonneg p.2), Real.sqrt_sq_eq_abs]
  simp only [Pi.div_apply, exactOmega_def, hsqrt_eq, mul_div_assoc']

/-- Fixed-dimension asymptotic equivalence `\Omega_n(Z_t) \sim 2 / (|Z_t| / \sqrt{n + 1})` as
`|Z_t| \to \infty`. -/
theorem exactOmega_isEquivalent_abs (n : ℕ) :
    Asymptotics.IsEquivalent (Filter.comap abs atTop) (exactOmega n)
      (fun Z ↦ 2 / (|Z| / Real.sqrt ((n : ℝ) + 1))) := by
  have hk : Tendsto (fun Z : ℝ ↦ (n, Z)) (Filter.comap abs atTop)
      (Filter.comap (fun p : ℕ × ℝ ↦ p.2 ^ 2 / ((p.1 : ℝ) + 1)) atTop) := by
    rw [tendsto_comap_iff]
    have habs : Tendsto (fun Z : ℝ ↦ |Z|) (Filter.comap abs atTop) atTop := tendsto_comap
    have hsq : Tendsto (fun Z : ℝ ↦ Z ^ 2 / ((n : ℝ) + 1)) (Filter.comap abs atTop) atTop := by
      have heq : (fun Z : ℝ ↦ Z ^ 2 / ((n : ℝ) + 1)) =
          fun Z : ℝ ↦ |Z| * |Z| * ((n : ℝ) + 1)⁻¹ :=
        funext fun Z ↦ by rw [← sq, sq_abs, div_eq_mul_inv]
      rw [heq]
      exact (habs.atTop_mul_atTop₀ habs).atTop_mul_const (by positivity)
    exact hsq
  simpa only [Function.comp_def] using exactOmega_isEquivalent_joint.comp_tendsto hk

end Section4_5

section Section4_6

/-- The all-ones vector `\boldsymbol{1} = (1, \dots, 1)^T` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def oneVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

/-- Unfolding lemma for `oneVec`. -/
theorem oneVec_def (n : ℕ) : oneVec n = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := rfl

/-- Coordinate evaluation of `oneVec`. -/
@[simp]
theorem oneVec_apply (n : ℕ) (i : Fin n) : oneVec n i = 1 := rfl

/-- The standard Markowitz mean-variance optimization objective
`h^T \alpha - \lambda h^T V h` with covariance matrix `V`. -/
@[expose] def mvoObjective {n : ℕ} (lam : ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (α h : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪h, α⟫ - lam * ⟪h, V.toEuclideanLin h⟫

/-- Unfolding lemma for `mvoObjective`. -/
theorem mvoObjective_def {n : ℕ} (lam : ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (α h : EuclideanSpace ℝ (Fin n)) :
    mvoObjective lam V α h = ⟪h, α⟫ - lam * ⟪h, V.toEuclideanLin h⟫ := rfl

/-- Evaluation lemma for `mvoObjective`. -/
@[simp]
theorem mvoObjective_apply {n : ℕ} (lam : ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (α h : EuclideanSpace ℝ (Fin n)) :
    mvoObjective lam V α h = ⟪h, α⟫ - lam * ⟪h, V.toEuclideanLin h⟫ := rfl

/-- The literal objective `h^T \alpha - \lambda h^T V^{-1} h` written in the source note (using
`V^{-1}` instead of `V`). -/
@[expose] def erroneousMvoObjective {n : ℕ} (lam : ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (α h : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪h, α⟫ - lam * ⟪h, V⁻¹.toEuclideanLin h⟫

/-- Unfolding lemma for `erroneousMvoObjective`. -/
theorem erroneousMvoObjective_def {n : ℕ} (lam : ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (α h : EuclideanSpace ℝ (Fin n)) :
    erroneousMvoObjective lam V α h = ⟪h, α⟫ - lam * ⟪h, V⁻¹.toEuclideanLin h⟫ := rfl

/-- Evaluation lemma for `erroneousMvoObjective`. -/
@[simp]
theorem erroneousMvoObjective_apply {n : ℕ} (lam : ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (α h : EuclideanSpace ℝ (Fin n)) :
    erroneousMvoObjective lam V α h = ⟪h, α⟫ - lam * ⟪h, V⁻¹.toEuclideanLin h⟫ := rfl

/-- `fullInvestmentHolding V α` satisfies the total net investment constraint `\hat{h}^T 1 = 1`
whenever `1^T V^{-1} α ≠ 0` (`\eqnlab{markowitz1}`). -/
theorem fullInvestmentHolding_budget {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ)
    (α : EuclideanSpace ℝ (Fin n)) (hOne : ⟪oneVec n, V⁻¹.toEuclideanLin α⟫ ≠ 0) :
    ⟪fullInvestmentHolding V α, oneVec n⟫ = 1 := by
  rw [fullInvestmentHolding_def]
  dsimp only
  rw [← oneVec_def n, real_inner_smul_left, real_inner_comm (oneVec n)]
  exact inv_mul_cancel₀ hOne

/-- For `V.PosDef` and `0 < lam`, `h₀ = (2λ)^{-1} V^{-1} α` is the unique strict global
maximizer of the repaired Markowitz objective `mvoObjective lam V α` over `ℝ^n`. -/
theorem mvoObjective_strictMax {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef) (α h : EuclideanSpace ℝ (Fin n))
    (hne : h ≠ (2 * lam)⁻¹ • V⁻¹.toEuclideanLin α) :
    mvoObjective lam V α h < mvoObjective lam V α ((2 * lam)⁻¹ • V⁻¹.toEuclideanLin α) := by
  set h₀ := (2 * lam)⁻¹ • V⁻¹.toEuclideanLin α
  set δ := h - h₀
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
  have hVh₀ : V.toEuclideanLin h₀ = (2 * lam)⁻¹ • α := by
    rw [show h₀ = (2 * lam)⁻¹ • V⁻¹.toEuclideanLin α from rfl, map_smul,
      toEuclideanLin_inv_mul_self hV]
  have hlin : ⟪δ, α⟫ - 2 * lam * ⟪δ, V.toEuclideanLin h₀⟫ = 0 := by
    rw [hVh₀, real_inner_smul_right]
    have : 2 * lam * ((2 * lam)⁻¹ * ⟪δ, α⟫) = ⟪δ, α⟫ := by
      rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hlam.ne'), one_mul]
    linarith
  have hquad : mvoObjective lam V α h₀ - mvoObjective lam V α h =
      lam * ⟪δ, V.toEuclideanLin δ⟫ := by
    have hh : h = h₀ + δ := (add_sub_cancel h₀ h).symm
    have hsym1 : ⟪h₀, V.toEuclideanLin δ⟫ = ⟪δ, V.toEuclideanLin h₀⟫ := by
      rw [inner_toEuclideanLin_symm hV h₀ δ, real_inner_comm]
    have hsym2 : ⟪V.toEuclideanLin δ, h₀⟫ = ⟪δ, V.toEuclideanLin h₀⟫ := by
      rw [real_inner_comm, hsym1]
    rw [mvoObjective_def, mvoObjective_def, hh, map_add, inner_add_left, inner_add_left,
      inner_add_right, inner_add_right, inner_toEuclideanLin_symm hV δ h₀, hsym1, hsym2]
    linarith [hlin]
  have hpos : 0 < lam * ⟪δ, V.toEuclideanLin δ⟫ := mul_pos hlam (inner_toEuclideanLin_pos hV hδ)
  linarith

/-- Sharp repaired constrained MVO theorem (`\eqnlab{markowitz1}`): when `0 < 1^T V^{-1} α`,
fixing `lam = 1^T V^{-1} α / 2` yields `0 < lam`, the budget constraint `\hat{h}^T 1 = 1`, and
strict global optimality of `fullInvestmentHolding V α` for `mvoObjective` over all `h` (hence
over `{h | ⟪h, oneVec n⟫ = 1}`). -/
theorem fullInvestmentHolding_mvo_strictMax {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.PosDef) {α : EuclideanSpace ℝ (Fin n)}
    (hOne : 0 < ⟪oneVec n, V⁻¹.toEuclideanLin α⟫) :
    let lam := ⟪oneVec n, V⁻¹.toEuclideanLin α⟫ / 2
    0 < lam ∧ ⟪fullInvestmentHolding V α, oneVec n⟫ = 1 ∧
      ∀ h, h ≠ fullInvestmentHolding V α →
        mvoObjective lam V α h < mvoObjective lam V α (fullInvestmentHolding V α) := by
  intro lam
  have hlam : 0 < lam := div_pos hOne zero_lt_two
  have h2lam : (2 * lam)⁻¹ = (⟪oneVec n, V⁻¹.toEuclideanLin α⟫)⁻¹ := by
    dsimp [lam]; ring_nf
  have hfull : fullInvestmentHolding V α = (2 * lam)⁻¹ • V⁻¹.toEuclideanLin α := by
    rw [fullInvestmentHolding_def]
    dsimp only
    rw [← oneVec_def n, h2lam]
  refine ⟨hlam, fullInvestmentHolding_budget V α hOne.ne', fun h hne ↦ ?_⟩
  rw [hfull] at hne ⊢
  exact mvoObjective_strictMax hlam hV α h hne

/-- Eliminating `\lambda` in `\eqnlab{mvlexact2}` via the total-net-investment constraint
`\hat{h}^T 1 = 1` recovers `fullInvestmentHolding V α` (`\eqnlab{markowitz1}`). -/
theorem multivariateLaplaceHoldingCov_eq_fullInvestmentHolding_of_budget {n : ℕ}
    (lam : ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (α : EuclideanSpace ℝ (Fin n))
    (hBudget : ⟪multivariateLaplaceHoldingCov lam V α, oneVec n⟫ = 1) :
    multivariateLaplaceHoldingCov lam V α = fullInvestmentHolding V α := by
  rw [multivariateLaplaceHoldingCov_def] at hBudget ⊢
  dsimp only at hBudget ⊢
  rw [real_inner_smul_left, real_inner_comm (oneVec n)] at hBudget
  have hcoeff : (2 * lam)⁻¹ * exactOmega n (mahalanobisDist V α 0) =
      (⟪oneVec n, V⁻¹.toEuclideanLin α⟫)⁻¹ :=
    eq_inv_of_mul_eq_one_left hBudget
  rw [hcoeff, fullInvestmentHolding_def]
  rfl

/-- Existence and uniqueness of the Lagrange multiplier `\lambda` solving the budget constraint
for `multivariateLaplaceHoldingCov`, together with equality with `fullInvestmentHolding V α`. -/
theorem existsUnique_lam_budget_multivariateLaplaceHoldingCov {n : ℕ}
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V.PosDef) {α : EuclideanSpace ℝ (Fin n)} (hα : α ≠ 0)
    (hOne : ⟪oneVec n, V⁻¹.toEuclideanLin α⟫ ≠ 0) :
    ∃! lam : ℝ, ⟪multivariateLaplaceHoldingCov lam V α, oneVec n⟫ = 1 := by
  have hZsq : 0 < mahalanobisDistSq V α 0 := by
    simpa only [mahalanobisDistSq_def, sub_zero] using mahalanobisForm_pos_of_ne_zero hV hα
  have hZ : mahalanobisDist V α 0 ≠ 0 := by
    rw [mahalanobisDist_def]; exact (Real.sqrt_pos.mpr hZsq).ne'
  have hOm : exactOmega n (mahalanobisDist V α 0) ≠ 0 := (exactOmega_pos hZ).ne'
  refine ⟨(exactOmega n (mahalanobisDist V α 0) / 2) * ⟪oneVec n, V⁻¹.toEuclideanLin α⟫, ?_, ?_⟩
  · dsimp only
    rw [multivariateLaplaceHoldingCov_def]
    dsimp only
    rw [real_inner_smul_left, real_inner_comm (oneVec n)]
    have hOm_ne : exactOmega n √(mahalanobisForm V (α - 0)) ≠ 0 := by
      simpa only [mahalanobisDist_apply] using hOm
    field_simp [hOm_ne, hOne]
  · intro lam hBudget
    rw [multivariateLaplaceHoldingCov_def] at hBudget
    dsimp only at hBudget
    rw [real_inner_smul_left, real_inner_comm (oneVec n)] at hBudget
    have hlam_ne : lam ≠ 0 := by
      intro h0
      subst h0
      simp only [mul_zero, inv_zero, zero_mul] at hBudget
      norm_num at hBudget
    field_simp [hlam_ne] at hBudget
    linarith

/-- Explicit formula for the budget-eliminated `\lambda` in `multivariateLaplaceHoldingCov` and
its sign positivity when `0 < 1^T V^{-1} α`. -/
theorem multivariateLaplaceHoldingCov_lam_budget_eq {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V.PosDef) {α : EuclideanSpace ℝ (Fin n)} (hα : α ≠ 0)
    (hOne : ⟪oneVec n, V⁻¹.toEuclideanLin α⟫ ≠ 0) :
    let lam := (exactOmega n (mahalanobisDist V α 0) / 2) * ⟪oneVec n, V⁻¹.toEuclideanLin α⟫
    ⟪multivariateLaplaceHoldingCov lam V α, oneVec n⟫ = 1 ∧
      multivariateLaplaceHoldingCov lam V α = fullInvestmentHolding V α ∧
      (0 < ⟪oneVec n, V⁻¹.toEuclideanLin α⟫ → 0 < lam) := by
  intro lam
  have hZsq : 0 < mahalanobisDistSq V α 0 := by
    simpa only [mahalanobisDistSq_def, sub_zero] using mahalanobisForm_pos_of_ne_zero hV hα
  have hZ : mahalanobisDist V α 0 ≠ 0 := by
    rw [mahalanobisDist_def]; exact (Real.sqrt_pos.mpr hZsq).ne'
  have hOm_pos : 0 < exactOmega n (mahalanobisDist V α 0) := exactOmega_pos hZ
  have hBudget : ⟪multivariateLaplaceHoldingCov lam V α, oneVec n⟫ = 1 := by
    rw [multivariateLaplaceHoldingCov_def]
    dsimp only
    rw [real_inner_smul_left, real_inner_comm (oneVec n)]
    dsimp [lam]
    have hOm_ne : exactOmega n √(mahalanobisForm V (α - 0)) ≠ 0 := by
      simpa only [mahalanobisDist_apply] using hOm_pos.ne'
    field_simp [hOm_ne, hOne]
  exact ⟨hBudget,
    multivariateLaplaceHoldingCov_eq_fullInvestmentHolding_of_budget lam V α hBudget,
    fun hpos ↦ mul_pos (div_pos hOm_pos zero_lt_two) hpos⟩

/-- Counterexample in dimension `n = 2` to the literal objective `h^T α - λ h^T V^{-1} h`:
`fullInvestmentHolding V α` fails to maximize `erroneousMvoObjective` both on the budget
hyperplane at `lam = 1^T V^{-1} α / 2` and globally for every `lam : ℝ`. -/
theorem erratum_mvoObjective_counterexample_dim2 :
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    V.PosDef ∧ α ≠ 0 ∧ 0 < ⟪oneVec 2, V⁻¹.toEuclideanLin α⟫ ∧
      (∃ h, ⟪h, oneVec 2⟫ = 1 ∧
        erroneousMvoObjective (⟪oneVec 2, V⁻¹.toEuclideanLin α⟫ / 2) V α
            (fullInvestmentHolding V α) <
          erroneousMvoObjective (⟪oneVec 2, V⁻¹.toEuclideanLin α⟫ / 2) V α h) ∧
      (∀ lam : ℝ, ∃ h,
        erroneousMvoObjective lam V α (fullInvestmentHolding V α) <
          erroneousMvoObjective lam V α h) := by
  intro V α
  have hV : V.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hα : α ≠ 0 := by
    intro h
    have h0 : α 0 = 0 := by rw [h]; rfl
    norm_num [α] at h0
  have hVinv : V⁻¹ = Matrix.diagonal ![1, 1 / 2] := by
    refine (diagonal_inv_matrix fun i ↦ by fin_cases i <;> norm_num).trans ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hVinv_α : V⁻¹.toEuclideanLin α = WithLp.toLp 2 ![2, 1 / 2] := by
    ext i
    simp only [hVinv, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    fin_cases i <;> norm_num [α]
  have hOne : ⟪oneVec 2, V⁻¹.toEuclideanLin α⟫ = 5 / 2 := by
    rw [hVinv_α, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [oneVec_apply]
  have hOne_pos : 0 < ⟪oneVec 2, V⁻¹.toEuclideanLin α⟫ := by rw [hOne]; norm_num
  have hfull : fullInvestmentHolding V α = WithLp.toLp 2 ![4 / 5, 1 / 5] := by
    ext i
    rw [fullInvestmentHolding_def]
    dsimp only
    rw [← oneVec_def 2, hOne, hVinv_α]
    fin_cases i <;> norm_num
  refine ⟨hV, hα, hOne_pos, ?_, ?_⟩
  · refine ⟨WithLp.toLp 2 ![3 / 5, 2 / 5], ?_, ?_⟩
    · rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [oneVec_apply]
    · rw [hOne, hfull, erroneousMvoObjective_def, erroneousMvoObjective_def, hVinv]
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
      norm_num [α]
  · intro lam
    rcases le_or_gt lam 0 with hle | hgt
    · refine ⟨WithLp.toLp 2 ![9 / 5, 1 / 5], ?_⟩
      rw [hfull, erroneousMvoObjective_def, erroneousMvoObjective_def, hVinv]
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
      norm_num [α]
      linarith
    · by_cases h5 : lam = 5
      · subst h5
        refine ⟨WithLp.toLp 2 ![-1 / 5, 1 / 5], ?_⟩
        rw [hfull, erroneousMvoObjective_def, erroneousMvoObjective_def, hVinv]
        simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
          Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
        norm_num [α]
      · set t := (1 - lam / 5) / lam
        refine ⟨WithLp.toLp 2 ![4 / 5, 1 / 5 + t], ?_⟩
        rw [hfull, erroneousMvoObjective_def, erroneousMvoObjective_def, hVinv]
        simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
          Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
        have hdiff : ((4 / 5 * 2 + (1 / 5 + t) * 1) -
            lam * ((1 * (4 / 5) * (4 / 5)) + (1 / 2 * (1 / 5 + t) * (1 / 5 + t)))) -
            ((4 / 5 * 2 + 1 / 5 * 1) -
            lam * ((1 * (4 / 5) * (4 / 5)) + (1 / 2 * (1 / 5) * (1 / 5)))) =
            (1 - lam / 5) ^ 2 / (2 * lam) := by
          dsimp [t]; field_simp [hgt.ne']; ring
        have hpos : 0 < (1 - lam / 5) ^ 2 / (2 * lam) := by
          refine div_pos (sq_pos_of_ne_zero ?_) (by positivity)
          intro hz; apply h5; linarith
        norm_num [α] at hdiff ⊢
        linarith

/-- Strong counterexample in dimension `n = 3` to the literal objective `h^T α - λ h^T V^{-1} h`:
for EVERY `lam : ℝ`, `fullInvestmentHolding V α` fails to maximize
`erroneousMvoObjective lam V α` even when restricted to the budget hyperplane `{h | h^T 1 = 1}`.
-/
theorem erratum_mvoObjective_counterexample_dim3 :
    let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
    let α : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 1, 1]
    V.PosDef ∧ α ≠ 0 ∧ 0 < ⟪oneVec 3, V⁻¹.toEuclideanLin α⟫ ∧
      ∀ lam : ℝ, ∃ h, ⟪h, oneVec 3⟫ = 1 ∧
        erroneousMvoObjective lam V α (fullInvestmentHolding V α) <
          erroneousMvoObjective lam V α h := by
  intro V α
  have hV : V.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hα : α ≠ 0 := by
    intro h
    have h0 : α 0 = 0 := by rw [h]; rfl
    norm_num [α] at h0
  have hVinv : V⁻¹ = Matrix.diagonal ![1, 1 / 2, 1 / 3] := by
    refine (diagonal_inv_matrix fun i ↦ by fin_cases i <;> norm_num).trans ?_
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hVinv_α : V⁻¹.toEuclideanLin α = WithLp.toLp 2 ![2, 1 / 2, 1 / 3] := by
    ext i
    simp only [hVinv, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    fin_cases i <;> norm_num [α]
  have hOne : ⟪oneVec 3, V⁻¹.toEuclideanLin α⟫ = 17 / 6 := by
    rw [hVinv_α, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num [oneVec_apply]
  have hOne_pos : 0 < ⟪oneVec 3, V⁻¹.toEuclideanLin α⟫ := by rw [hOne]; norm_num
  have hfull : fullInvestmentHolding V α = WithLp.toLp 2 ![12 / 17, 3 / 17, 2 / 17] := by
    ext i
    rw [fullInvestmentHolding_def]
    dsimp only
    rw [← oneVec_def 3, hOne, hVinv_α]
    fin_cases i <;> norm_num
  refine ⟨hV, hα, hOne_pos, fun lam ↦ ?_⟩
  rcases lt_trichotomy lam 0 with hlt | rfl | hgt
  · refine ⟨WithLp.toLp 2 ![12 / 17, 20 / 17, -15 / 17], ?_, ?_⟩
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; norm_num [oneVec_apply]
    · rw [hfull, erroneousMvoObjective_def, erroneousMvoObjective_def, hVinv]
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
        Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
      norm_num [α]
      linarith
  · refine ⟨WithLp.toLp 2 ![29 / 17, -14 / 17, 2 / 17], ?_, ?_⟩
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; norm_num [oneVec_apply]
    · rw [hfull, erroneousMvoObjective_def, erroneousMvoObjective_def, hVinv]
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
        Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
      norm_num [α]
  · refine ⟨WithLp.toLp 2 ![12 / 17, 2 / 17, 3 / 17], ?_, ?_⟩
    · rw [PiLp.inner_apply, Fin.sum_univ_three]; norm_num [oneVec_apply]
    · rw [hfull, erroneousMvoObjective_def, erroneousMvoObjective_def, hVinv]
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
        Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
      norm_num [α]
      linarith

/-- Counterexample to the claim that `fullInvestmentHolding` (`\eqnlab{markowitz1}`) is a
Euclidean unit vector (`‖\hat{h}‖ = 1`) by virtue of the budget constraint `\hat{h}^T 1 = 1`. -/
theorem erratum_fullInvestmentHolding_not_unit_norm :
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -1]
    V.PosDef ∧ α ≠ 0 ∧ ⟪oneVec 2, V⁻¹.toEuclideanLin α⟫ ≠ 0 ∧
      ⟪fullInvestmentHolding V α, oneVec 2⟫ = 1 ∧
      ‖fullInvestmentHolding V α‖ = Real.sqrt 5 ∧
      ‖fullInvestmentHolding V α‖ ≠ 1 := by
  intro V α
  have hV : V.PosDef := Matrix.PosDef.one
  have hα : α ≠ 0 := by
    intro h
    have h0 : α 0 = 0 := by rw [h]; rfl
    norm_num [α] at h0
  have hVinv_α : V⁻¹.toEuclideanLin α = α := by
    simp [V]
  have hOne : ⟪oneVec 2, V⁻¹.toEuclideanLin α⟫ = 1 := by
    rw [hVinv_α, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [oneVec_apply, α]
  have hOne_ne : ⟪oneVec 2, V⁻¹.toEuclideanLin α⟫ ≠ 0 := by rw [hOne]; norm_num
  have hfull : fullInvestmentHolding V α = α := by
    rw [fullInvestmentHolding_def]
    dsimp only
    rw [← oneVec_def 2, hOne, hVinv_α, inv_one, one_smul]
  have hnorm_sq : ‖fullInvestmentHolding V α‖ ^ 2 = 5 := by
    rw [hfull, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [α]
  have hnorm : ‖fullInvestmentHolding V α‖ = Real.sqrt 5 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
  have hne1 : ‖fullInvestmentHolding V α‖ ≠ 1 := by
    intro h
    have hsq : ‖fullInvestmentHolding V α‖ ^ 2 = 1 := by rw [h, one_pow]
    linarith
  exact ⟨hV, hα, hOne_ne, fullInvestmentHolding_budget V α hOne_ne, hnorm, hne1⟩

/-- Intended-domain non-vacuity witness on a non-diagonal `2 × 2` positive definite matrix
`S = Matrix.of ![![2, 1], ![1, 2]]`, `V = (3 / 2) • S = gedCovScale 2 1 • S`, `\alpha = (1, 1)^T`,
and `\lambda = 1`, jointly satisfying all main hypotheses and conclusions of Sections 4.2–4.6. -/
theorem nonvacuity_multivariateLaplace_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := ((3 : ℝ) / 2) • S
    let α : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    S.PosDef ∧ V = gedCovScale 2 1 • S ∧ V.PosDef ∧ α ≠ 0 ∧
      0 < laplaceCriticalRoot 2 (mahalanobisDist S α 0) ∧
      laplaceCriticalRoot 2 (mahalanobisDist S α 0) < Real.sqrt 2 ∧
      IsCriticalRoot (fun u ↦ Real.exp (-Real.sqrt (2 * u))) 2 S α
        (laplaceCriticalRoot 2 (mahalanobisDist S α 0)) ∧
      ellipsoidalHolding (fun u ↦ Real.exp (-Real.sqrt (2 * u))) 1 S α
          (laplaceCriticalRoot 2 (mahalanobisDist S α 0)) =
        multivariateLaplaceHoldingSigma 1 S α ∧
      multivariateLaplaceHoldingSigma 1 S α = multivariateLaplaceHoldingCov 1 V α ∧
      exactOmega 2 (mahalanobisDist V α 0) ≠ conjecturedOmega (mahalanobisDist V α 0) ∧
      multivariateLaplaceHoldingCov 1 V α ≠ conjecturedMultivariateHolding 1 V α ∧
      ⟪fullInvestmentHolding V α, oneVec 2⟫ = 1 := by
  intro S V α
  have hSsym : S.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S]
  have hS : S.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hSsym fun x hx ↦ ?_
    have hsum : star x ⬝ᵥ S.mulVec x = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, S]
      norm_num
      ring
    have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      have hne : ∃ i : Fin 2, x i ≠ 0 := Function.ne_iff.mp hx
      rcases hne with ⟨i, hi⟩
      fin_cases i
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hi) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hi)
    rw [hsum]
    linarith [sq_nonneg (x 0 + x 1)]
  have hV_eq : V = gedCovScale 2 1 • S := by
    dsimp [V]
    rw [gedCovScale_one 2]
    norm_num
  have hV_cov : V = ((((2 : ℕ) : ℝ) + 1) / 2) • S := by
    dsimp [V]
    norm_num
  have hV : V.PosDef := hV_cov ▸ posDef_cov_of_posDef_sigma hS
  have hα : α ≠ 0 := by
    intro h
    have h0 : α 0 = 0 := by rw [h]; rfl
    norm_num [α] at h0
  have hZ'sq : 0 < mahalanobisDistSq S α 0 := by
    simpa only [mahalanobisDistSq_def, sub_zero] using mahalanobisForm_pos_of_ne_zero hS hα
  have hZ' : 0 < mahalanobisDist S α 0 := by
    rw [mahalanobisDist_def]; exact Real.sqrt_pos.mpr hZ'sq
  have hZsq : 0 < mahalanobisDistSq V α 0 := by
    simpa only [mahalanobisDistSq_def, sub_zero] using mahalanobisForm_pos_of_ne_zero hV hα
  have hZ : mahalanobisDist V α 0 ≠ 0 := by
    rw [mahalanobisDist_def]; exact (Real.sqrt_pos.mpr hZsq).ne'
  have hOne : ⟪oneVec 2, V⁻¹.toEuclideanLin α⟫ ≠ 0 := by
    intro h0
    have hpos : 0 < ⟪oneVec 2, V⁻¹.toEuclideanLin α⟫ := by
      have hα1 : oneVec 2 = α := by ext i; fin_cases i <;> rfl
      simpa only [mahalanobisForm_def, hα1] using mahalanobisForm_pos_of_ne_zero hV hα
    exact hpos.ne' h0
  refine ⟨hS, hV_eq, hV, hα, laplaceCriticalRoot_pos 2 hZ', laplaceCriticalRoot_lt_sqrt_two 2 hZ',
    isCriticalRoot_laplaceCriticalRoot (by omega) hS hα,
    ellipsoidalHolding_eq_multivariateLaplaceHoldingSigma (by omega) 1 hS hα, ?_,
    (conjecturedOmega_lt_exactOmega hZ).ne',
    multivariateLaplaceHoldingCov_ne_conjectured one_ne_zero hV hα,
    fullInvestmentHolding_budget V α hOne⟩
  rw [hV_cov]
  exact multivariateLaplaceHoldingSigma_eq_cov 1 hS α

end Section4_6

end Papers.arxiv_2411_08967

end

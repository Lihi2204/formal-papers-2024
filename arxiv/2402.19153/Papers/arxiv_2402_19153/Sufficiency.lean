module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. M. Aldaz, H. Render, "Asympotic bounds
   for Bombieri's inequality on products of homogeneous polynomials", arXiv:2402.19153 (v1),
   https://arxiv.org/abs/2402.19153. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_2402_19153.Background

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Sufficiency Criteria for Asymptotic Khavinson–Shapiro Bounds

This module formalizes Section 3 and the sufficiency parts of the main theorem and corollary in
J. M. Aldaz and H. Render, *Asympotic bounds for Bombieri's inequality on products of homogeneous
polynomials* (`arXiv:2402.19153v1`), proved under standard Lean axioms:

1. **Coordinate and multi-index derivative product bounds**: via the Newman–Shapiro identity, for
   any polynomials `P` and `Q` we establish the coordinate-degree product inequality
   `‖(pderiv j P) * Q‖_a^2 ≤ P.degreeOf j * ‖P * Q‖_a^2`, hence
   `‖(pderiv j P) * Q‖_a ≤ P.degreeOf j * ‖P * Q‖_a ≤ k * ‖P * Q‖_a` whenever
   `P.totalDegree ≤ k`, and by induction `‖partialDeriv α P * Q‖_a ≤ k ^ |α| * ‖P * Q‖_a`.
2. **Polar–Gaussian spherical identity and Gamma ratio inequality**: for any homogeneous degree-`N`
   polynomial `F` on `ℂ^d` (`1 ≤ d`), integrating in polar coordinates against Lebesgue volume on
   `EuclideanSpace ℂ (Fin d)` yields
   `2 * π ^ d * ‖F‖_a^2 = Γ(N + d) * ∫_{S^{2d-1}} ‖F(η)‖^2 dη`, combined with the lower bound
   `x ^ s * Γ(x) ≤ Γ(x + s)` for `0 < x` and `s : ℕ`.
3. **Explicit Khavinson–Shapiro lower constant, exponent bound, and extremal product estimate**:
   we define `ksLowerConstant P k ρ` ($C_1$), prove compactness attainment and strict positivity
   under absence of common nonzero roots of `{∂^α P : |α| = ρ}`, establish the explicit
   $(m + d)^{(k - \rho)/2}$ product norm lower bound, prove the best-squared-constant estimate,
   deduce `k - ρ ≤ khavinsonShapiroExponent P`, and derive the $O(\sqrt{m^{k - \rho}})$ lower
   bound on `apolarInfProduct m P`.

## Main declarations

- `Papers.«arxiv-2402.19153».fischerNorm_pderiv_mul_sq_le`,
  `Papers.«arxiv-2402.19153».fischerNorm_pderiv_mul_le`,
  `Papers.«arxiv-2402.19153».fischerNorm_partialDeriv_mul_le`
- `Papers.«arxiv-2402.19153».two_mul_pi_pow_mul_fischerNorm_sq_eq_gamma_mul_integral_toSphere`,
  `Papers.«arxiv-2402.19153».pow_mul_gamma_le_gamma_add_nat`
- `Papers.«arxiv-2402.19153».card_finsuppAntidiag_fin`,
  `Papers.«arxiv-2402.19153».ksLowerConstant`,
  `Papers.«arxiv-2402.19153».ksLowerConstant_def`,
  `Papers.«arxiv-2402.19153».exists_isMinOn_sphere_sum_norm_eval_partialDeriv_sq`,
  `Papers.«arxiv-2402.19153».ksLowerConstant_pos`,
  `Papers.«arxiv-2402.19153».fischerNorm_mul_ge_ksLowerConstant`,
  `Papers.«arxiv-2402.19153».fischerNorm_mul_ge_ksLowerConstant_of_pos_dim`,
  `Papers.«arxiv-2402.19153».ksLowerConstant_pos_and_fischerNorm_mul_ge`,
  `Papers.«arxiv-2402.19153».ksLowerConstant_sq_eq_and_fischerNorm_mul_sq_ge`
- `Papers.«arxiv-2402.19153».sub_le_khavinsonShapiroExponent_of_no_common_zero`,
  `Papers.«arxiv-2402.19153».exists_apolarInfProduct_ge_of_no_common_zero`

## Source correspondence

- `main.tex`, Section 1 (lines 122–141, 256–270):
  - Theorem 1 (`\label{ThmMain1}`, eq. `\label{KS}`, sufficiency part): `ksLowerConstant`,
    `fischerNorm_mul_ge_ksLowerConstant`, `ksLowerConstant_pos_and_fischerNorm_mul_ge`.
  - Corollary 2 (`\label{cor1}`, eq. `\label{inf}`, sufficiency part):
    `exists_apolarInfProduct_ge_of_no_common_zero`.
- `main.tex`, Section 3 (lines 397–559):
  - Lemma 3 (`\label{derivative}`, eq. `\label{lemma10KS}`): `fischerNorm_pderiv_mul_sq_le`,
    `fischerNorm_pderiv_mul_le`, iterated multi-index estimate `fischerNorm_partialDeriv_mul_le`.
  - Polar–Gaussian and Gamma bounds:
    `two_mul_pi_pow_mul_fischerNorm_sq_eq_gamma_mul_integral_toSphere`,
    `pow_mul_gamma_le_gamma_add_nat`.
  - Theorem 4 (`\label{mainbis}`) and squared-constant remark:
    `sub_le_khavinsonShapiroExponent_of_no_common_zero`,
    `ksLowerConstant_sq_eq_and_fischerNorm_mul_sq_ge`.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2402_19153

/-! ### 1. Coordinate and Multi-Index Derivative Product Bounds -/

section DerivativeBounds

private lemma partialDeriv_eq_zero_of_notMem_biUnion_Iic' {σ R : Type*} [CommSemiring R]
    [DecidableEq σ] {R_poly : MvPolynomial σ R} {γ : σ →₀ ℕ}
    (hγ : γ ∉ R_poly.support.biUnion Finset.Iic) : partialDeriv γ R_poly = 0 := by
  rw [partialDeriv_eq_multiFactorial_smul_hasseDeriv]
  suffices MvPolynomial.hasseDeriv γ R_poly = 0 by rw [this, smul_zero]
  refine MvPolynomial.ext _ _ fun β ↦ ?_
  have hc : R_poly.coeff (β + γ) = 0 := by
    by_contra hne
    exact hγ (Finset.mem_biUnion.mpr ⟨β + γ, MvPolynomial.mem_support_iff.mpr hne,
      Finset.mem_Iic.mpr le_add_self⟩)
  simp [MvPolynomial.hasseDeriv_coeff, hc]

private lemma totalDegree_partialDeriv_le {σ R : Type*} [CommSemiring R]
    (α : σ →₀ ℕ) (P : MvPolynomial σ R) :
    (partialDeriv α P).totalDegree ≤ P.totalDegree := by
  refine Finset.sup_le fun β hβ ↦ ?_
  rw [MvPolynomial.mem_support_iff, partialDeriv_eq_multiFactorial_smul_hasseDeriv,
    ← Nat.cast_smul_eq_nsmul R, MvPolynomial.coeff_smul, MvPolynomial.hasseDeriv_coeff,
    smul_eq_mul] at hβ
  have hc : P.coeff (β + α) ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hβ)
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
  change (β + α).degree ≤ P.totalDegree at hle
  have hdeg : (β + α).degree = β.degree + α.degree := map_add Finsupp.degree β α
  change β.degree ≤ P.totalDegree
  omega

/-- Squared coordinate-degree product bound via the Newman–Shapiro identity:
`‖(pderiv j P) * Q‖_a^2 ≤ P.degreeOf j * ‖P * Q‖_a^2` for all polynomials `P` and `Q`. -/
theorem fischerNorm_pderiv_mul_sq_le {σ 𝕜 : Type*} [RCLike 𝕜] (j : σ) (P Q : MvPolynomial σ 𝕜) :
    MvPolynomial.fischerNorm (MvPolynomial.pderiv j P * Q) ^ 2 ≤
      (P.degreeOf j : ℝ) * MvPolynomial.fischerNorm (P * Q) ^ 2 := by
  classical
  let R := conjCoeff P
  let s₁ : Finset (σ →₀ ℕ) := (conjCoeff (MvPolynomial.pderiv j P)).support.biUnion Finset.Iic
  let emb : (σ →₀ ℕ) ↪ (σ →₀ ℕ) := ⟨fun α ↦ α + Finsupp.single j 1, add_left_injective _⟩
  let s₂ : Finset (σ →₀ ℕ) := s₁.map emb ∪ R.support.biUnion Finset.Iic
  have hpderiv_conj : conjCoeff (MvPolynomial.pderiv j P) =
      partialDeriv (Finsupp.single j 1) R := by
    rw [partialDeriv_single_one, ← partialDeriv_single_one j P,
      ← partialDeriv_conjCoeff, partialDeriv_single_one]
  rw [fischerNorm_mul_sq_eq_sum_of_support (MvPolynomial.pderiv j P) Q
      (s := s₁) (fun _ hα ↦ partialDeriv_eq_zero_of_notMem_biUnion_Iic' hα),
    fischerNorm_mul_sq_eq_sum_of_support P Q (s := s₂) (fun β hβ ↦
      partialDeriv_eq_zero_of_notMem_biUnion_Iic'
        (fun hm ↦ hβ (Finset.mem_union_right _ hm)))]
  have hterm_le : ∀ α ∈ s₁,
      ((MvPolynomial.multiFactorial α : ℝ)⁻¹) *
        MvPolynomial.fischerNorm
          (MvPolynomial.diffOp (partialDeriv α (conjCoeff (MvPolynomial.pderiv j P))) Q) ^ 2 ≤
      (P.degreeOf j : ℝ) * (((MvPolynomial.multiFactorial (emb α) : ℝ)⁻¹) *
        MvPolynomial.fischerNorm (MvPolynomial.diffOp (partialDeriv (emb α) R) Q) ^ 2) := by
    intro α _
    have hcomp : partialDeriv α (conjCoeff (MvPolynomial.pderiv j P)) =
        partialDeriv (emb α) R := by
      rw [hpderiv_conj, ← partialDeriv_add_index]
      rfl
    rw [hcomp]
    by_cases hlt : P.degreeOf j < α j + 1
    · have hdeg_eq : R.degreeOf j = P.degreeOf j := degreeOf_conjCoeff j P
      have hzero : partialDeriv (emb α) R = 0 := by
        apply partialDeriv_eq_zero_of_degreeOf_lt (j := j)
        simpa [emb, R, hdeg_eq] using hlt
      simp [hzero]
    · push Not at hlt
      have hfac : (MvPolynomial.multiFactorial (emb α) : ℝ) =
          ((α j + 1 : ℕ) : ℝ) * (MvPolynomial.multiFactorial α : ℝ) := by
        exact_mod_cast MvPolynomial.multiFactorial_add_single α j
      have hpos : ((α j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hcoeff : ((MvPolynomial.multiFactorial α : ℝ)⁻¹) =
          ((α j + 1 : ℕ) : ℝ) * ((MvPolynomial.multiFactorial (emb α) : ℝ)⁻¹) := by
        rw [hfac, mul_inv, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
      rw [hcoeff, mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast hlt
  calc
    ∑ α ∈ s₁, ((MvPolynomial.multiFactorial α : ℝ)⁻¹) *
        MvPolynomial.fischerNorm
          (MvPolynomial.diffOp (partialDeriv α (conjCoeff (MvPolynomial.pderiv j P))) Q) ^ 2
      ≤ ∑ α ∈ s₁, (P.degreeOf j : ℝ) * (((MvPolynomial.multiFactorial (emb α) : ℝ)⁻¹) *
          MvPolynomial.fischerNorm (MvPolynomial.diffOp (partialDeriv (emb α) R) Q) ^ 2) :=
        Finset.sum_le_sum hterm_le
    _ = (P.degreeOf j : ℝ) * ∑ β ∈ s₁.map emb, ((MvPolynomial.multiFactorial β : ℝ)⁻¹) *
          MvPolynomial.fischerNorm (MvPolynomial.diffOp (partialDeriv β R) Q) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_map]
    _ ≤ (P.degreeOf j : ℝ) * ∑ β ∈ s₂, ((MvPolynomial.multiFactorial β : ℝ)⁻¹) *
          MvPolynomial.fischerNorm (MvPolynomial.diffOp (partialDeriv β R) Q) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun _ _ _ ↦ by positivity)

/-- Coordinate partial derivative bound for products in apolar norm: if `P.totalDegree ≤ k`, then
`‖(pderiv j P) * Q‖_a ≤ P.degreeOf j * ‖P * Q‖_a ≤ k * ‖P * Q‖_a`. -/
theorem fischerNorm_pderiv_mul_le {σ 𝕜 : Type*} [RCLike 𝕜] {k : ℕ} {P : MvPolynomial σ 𝕜}
    (hP : P.totalDegree ≤ k) (j : σ) (Q : MvPolynomial σ 𝕜) :
    MvPolynomial.fischerNorm (MvPolynomial.pderiv j P * Q) ≤
      (P.degreeOf j : ℝ) * MvPolynomial.fischerNorm (P * Q) ∧
    (P.degreeOf j : ℝ) * MvPolynomial.fischerNorm (P * Q) ≤
      (k : ℝ) * MvPolynomial.fischerNorm (P * Q) := by
  refine ⟨?_, ?_⟩
  · have hsq : MvPolynomial.fischerNorm (MvPolynomial.pderiv j P * Q) ^ 2 ≤
        ((P.degreeOf j : ℝ) * MvPolynomial.fischerNorm (P * Q)) ^ 2 := by
      refine (fischerNorm_pderiv_mul_sq_le j P Q).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hn : P.degreeOf j ≤ P.degreeOf j ^ 2 := Nat.le_self_pow two_ne_zero _
      exact_mod_cast hn
    have hnn : 0 ≤ (P.degreeOf j : ℝ) * MvPolynomial.fischerNorm (P * Q) :=
      mul_nonneg (Nat.cast_nonneg _) (MvPolynomial.fischerNorm_nonneg _)
    exact (abs_le_of_sq_le_sq' hsq hnn).2
  · refine mul_le_mul_of_nonneg_right ?_ (MvPolynomial.fischerNorm_nonneg _)
    exact_mod_cast (MvPolynomial.degreeOf_le_totalDegree P j).trans hP

/-- Iterated multi-index partial derivative bound for products in apolar norm: if
`P.totalDegree ≤ k`, then `‖partialDeriv α P * Q‖_a ≤ k ^ |α| * ‖P * Q‖_a`. -/
theorem fischerNorm_partialDeriv_mul_le {σ 𝕜 : Type*} [RCLike 𝕜] {k : ℕ} {P : MvPolynomial σ 𝕜}
    (hP : P.totalDegree ≤ k) (α : σ →₀ ℕ) (Q : MvPolynomial σ 𝕜) :
    MvPolynomial.fischerNorm (partialDeriv α P * Q) ≤
      (k : ℝ) ^ α.degree * MvPolynomial.fischerNorm (P * Q) := by
  classical
  induction α using Finsupp.induction with
  | zero => simp
  | single_add j n β hj hn ih =>
    have hstep_single : ∀ (m : ℕ) (R : MvPolynomial σ 𝕜), R.totalDegree ≤ k →
        MvPolynomial.fischerNorm (partialDeriv (Finsupp.single j m) R * Q) ≤
          (k : ℝ) ^ m * MvPolynomial.fischerNorm (R * Q) := by
      intro m
      induction m with
      | zero => intro R _; simp
      | succ m ihm =>
        intro R hR
        have hsplit : Finsupp.single j (m + 1) =
            Finsupp.single j 1 + Finsupp.single j m := by
          rw [← Finsupp.single_add, add_comm]
        rw [hsplit, partialDeriv_add_index, partialDeriv_single_one]
        have hdegR : (partialDeriv (Finsupp.single j m) R).totalDegree ≤ k :=
          (totalDegree_partialDeriv_le _ R).trans hR
        have h1 := (fischerNorm_pderiv_mul_le hdegR j Q).1.trans
          (fischerNorm_pderiv_mul_le hdegR j Q).2
        calc
          MvPolynomial.fischerNorm
              (MvPolynomial.pderiv j (partialDeriv (Finsupp.single j m) R) * Q)
            ≤ (k : ℝ) * MvPolynomial.fischerNorm (partialDeriv (Finsupp.single j m) R * Q) := h1
          _ ≤ (k : ℝ) * ((k : ℝ) ^ m * MvPolynomial.fischerNorm (R * Q)) :=
              mul_le_mul_of_nonneg_left (ihm R hR) (Nat.cast_nonneg k)
          _ = (k : ℝ) ^ (m + 1) * MvPolynomial.fischerNorm (R * Q) := by rw [pow_succ']; ring
    have hdeg_add : (Finsupp.single j n + β).degree = n + β.degree := by
      rw [map_add, Finsupp.degree_single]
    rw [partialDeriv_add_index, hdeg_add, pow_add, mul_assoc]
    exact (hstep_single n (partialDeriv β P) ((totalDegree_partialDeriv_le β P).trans hP)).trans
      (mul_le_mul_of_nonneg_left ih (by positivity))

end DerivativeBounds

/-! ### 2. Polar–Gaussian Spherical Identity and Gamma Ratio Bound -/

section PolarAndGamma

private lemma finrank_real_euclideanSpace_complex (d : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) = 2 * d := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin d)), Complex.finrank_real_complex,
    finrank_euclideanSpace_fin]

/-- Polar–Gaussian representation of the squared apolar norm of a homogeneous polynomial on
`ℂ^d` (`1 ≤ d`) as a surface integral over the unit sphere `S^{2d-1}`:
`2 * π ^ d * ‖F‖_a^2 = Γ(N + d) * ∫_{S^{2d-1}} ‖F(η)‖^2 dη`. -/
theorem two_mul_pi_pow_mul_fischerNorm_sq_eq_gamma_mul_integral_toSphere {d N : ℕ}
    (hd : 1 ≤ d) {F : MvPolynomial (Fin d) ℂ} (hF : F.IsHomogeneous N) :
    2 * Real.pi ^ d * MvPolynomial.fischerNorm F ^ 2 =
      Real.Gamma (N + d : ℝ) *
        ∫ η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1,
          ‖MvPolynomial.eval (η.1 : Fin d → ℂ) F‖ ^ 2
          ∂(volume : Measure (EuclideanSpace ℂ (Fin d))).toSphere := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) = 2 * d :=
    finrank_real_euclideanSpace_complex d
  have hnt : Nontrivial (EuclideanSpace ℂ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hpi : Real.pi ^ d ≠ 0 := pow_ne_zero d Real.pi_ne_zero
  rw [fischerNorm_sq_eq_bargmannIntegral F,
    show 2 * Real.pi ^ d * ((Real.pi ^ d)⁻¹ * ∫ z : EuclideanSpace ℂ (Fin d),
        ‖MvPolynomial.eval (z : Fin d → ℂ) F‖ ^ 2 * Real.exp (-‖z‖ ^ 2)) =
      2 * ∫ z : EuclideanSpace ℂ (Fin d),
        ‖MvPolynomial.eval (z : Fin d → ℂ) F‖ ^ 2 * Real.exp (-‖z‖ ^ 2) by
      field_simp [hpi],
    TauCeti.integral_eq_integral_Ioi_integral_toSphere _
      (integrable_norm_eval_sq_exp_neg_norm_sq F)]
  set S_int : ℝ := ∫ η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1,
    ‖MvPolynomial.eval (η.1 : Fin d → ℂ) F‖ ^ 2
    ∂(volume : Measure (EuclideanSpace ℂ (Fin d))).toSphere
  have hinner (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      r ^ (Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) - 1) •
        (∫ η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1,
          ‖MvPolynomial.eval ((r • η.1 : EuclideanSpace ℂ (Fin d)) : Fin d → ℂ) F‖ ^ 2 *
            Real.exp (-‖r • η.1‖ ^ 2)
          ∂(volume : Measure (EuclideanSpace ℂ (Fin d))).toSphere) =
      (r ^ ((2 * d + 2 * N - 1 : ℕ) : ℝ) * Real.exp (-r ^ (2 : ℝ))) * S_int := by
    have hr_pos : 0 < r := mem_Ioi.mp hr
    have hη (η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :
        ‖MvPolynomial.eval ((r • η.1 : EuclideanSpace ℂ (Fin d)) : Fin d → ℂ) F‖ ^ 2 *
          Real.exp (-‖r • η.1‖ ^ 2) =
        (r ^ (2 * N) * Real.exp (-r ^ 2)) * ‖MvPolynomial.eval (η.1 : Fin d → ℂ) F‖ ^ 2 := by
      have hc : ((r • η.1 : EuclideanSpace ℂ (Fin d)) : Fin d → ℂ) =
          (r : ℂ) • (η.1 : Fin d → ℂ) := by
        ext i; simp [Complex.real_smul]
      rw [hc, hF.eval_smul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le, mul_pow, ← pow_mul, mul_comm N 2,
        norm_smul, norm_eq_of_mem_sphere η, mul_one, Real.norm_of_nonneg hr_pos.le]
      ring
    rw [integral_congr_ae (ae_of_all _ hη), integral_const_mul, smul_eq_mul, hfin,
      Real.rpow_natCast, Real.rpow_two, ← mul_assoc]
    congr 1
    rw [← mul_assoc, ← pow_add, show 2 * d - 1 + 2 * N = 2 * d + 2 * N - 1 by omega]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const,
    integral_rpow_mul_exp_neg_rpow two_pos (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))]
  have harg : (((2 * d + 2 * N - 1 : ℕ) : ℝ) + 1) / 2 = (N + d : ℝ) := by
    have hsub : ((2 * d + 2 * N - 1 : ℕ) : ℝ) + 1 = ((2 * d + 2 * N : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega)
    rw [hsub]; push_cast; ring
  rw [harg]; ring

/-- Elementary Gamma ratio lower bound: for `0 < x` and `s : ℕ`,
`x ^ s * Γ(x) ≤ Γ(x + s)`. -/
theorem pow_mul_gamma_le_gamma_add_nat {x : ℝ} (hx : 0 < x) (s : ℕ) :
    x ^ s * Real.Gamma x ≤ Real.Gamma (x + s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hxs_pos : 0 < x + (s : ℝ) := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hxs_pos.ne', pow_succ']
    calc
      x * x ^ s * Real.Gamma x = x * (x ^ s * Real.Gamma x) := by ring
      _ ≤ (x + s) * (x ^ s * Real.Gamma x) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith [Nat.cast_nonneg (α := ℝ) s]
      _ ≤ (x + s) * Real.Gamma (x + s) :=
          mul_le_mul_of_nonneg_left ih hxs_pos.le

end PolarAndGamma

/-! ### 3. Explicit Constant $C_1$, Sufficiency Theorem, and Extremal Infimum Corollary -/

section SufficiencyMain

/-- Number of multi-indices `α : Fin d →₀ ℕ` of total degree `ρ`:
`#(Finset.univ.finsuppAntidiag ρ) = (d + ρ - 1).choose ρ`. -/
theorem card_finsuppAntidiag_fin (d ρ : ℕ) :
    ((Finset.univ : Finset (Fin d)).finsuppAntidiag ρ).card = (d + ρ - 1).choose ρ := by
  rw [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_fin,
    Nat.multichoose_eq]

private lemma continuous_eval_complex_euclidean {d : ℕ} (Q : MvPolynomial (Fin d) ℂ) :
    Continuous (fun z : EuclideanSpace ℂ (Fin d) ↦ MvPolynomial.eval (z : Fin d → ℂ) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
      have hadd := hp.add hq
      exact hadd.congr fun z ↦ by simp
  | mul_X p i hp =>
      have hcoord : Continuous (fun z : EuclideanSpace ℂ (Fin d) ↦ (z : Fin d → ℂ) i) :=
        (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
      have hmul := hp.mul hcoord
      exact hmul.congr fun z ↦ by simp

private lemma continuous_sum_norm_eval_partialDeriv_sq {d : ℕ}
    (P : MvPolynomial (Fin d) ℂ) (ρ : ℕ) :
    Continuous (fun η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      ∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag ρ,
        ‖MvPolynomial.eval (η.1 : Fin d → ℂ) (partialDeriv α P)‖ ^ 2) := by
  have hterm (α : Fin d →₀ ℕ) : Continuous (fun η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      ‖MvPolynomial.eval (η.1 : Fin d → ℂ) (partialDeriv α P)‖ ^ 2) :=
    (((continuous_eval_complex_euclidean (partialDeriv α P)).comp
      continuous_subtype_val).norm).pow 2
  fun_prop

private lemma continuous_sqrt_sum_norm_eval_partialDeriv_sq {d : ℕ}
    (P : MvPolynomial (Fin d) ℂ) (ρ : ℕ) :
    Continuous (fun η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      Real.sqrt (∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag ρ,
        ‖MvPolynomial.eval (η.1 : Fin d → ℂ) (partialDeriv α P)‖ ^ 2)) :=
  Real.continuous_sqrt.comp (continuous_sum_norm_eval_partialDeriv_sq P ρ)

private lemma sphere_complex_nonempty {d : ℕ} (hd : 1 ≤ d) :
    (Set.univ : Set (sphere (0 : EuclideanSpace ℂ (Fin d)) 1)).Nonempty := by
  let j₀ : Fin d := ⟨0, hd⟩
  let v : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single j₀ 1
  have hv : v ∈ sphere (0 : EuclideanSpace ℂ (Fin d)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact EuclideanSpace.orthonormal_single.1 j₀
  exact ⟨⟨v, hv⟩, mem_univ _⟩

/-- Explicit constant $C_1$ in the sufficiency part of the Khavinson–Shapiro lower bound:
$$C_1 = k^{-\rho} \binom{d + \rho - 1}{\rho}^{-1/2}
  \inf_{\eta \in \mathbb{S}^{2d-1}} \left(\sum_{|\alpha| = \rho}
    |\partial^\alpha P(\eta)|^2\right)^{1/2}.$$ -/
noncomputable def ksLowerConstant {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (k ρ : ℕ) : ℝ :=
  (k : ℝ) ^ (-(ρ : ℤ)) * ((Nat.choose (d + ρ - 1) ρ : ℝ) ^ (-(1 / 2 : ℝ))) *
    sInf ((fun η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      Real.sqrt (∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag ρ,
        ‖MvPolynomial.eval (η.1 : Fin d → ℂ) (partialDeriv α P)‖ ^ 2)) '' Set.univ)

/-- Definitional expansion of `ksLowerConstant`. -/
theorem ksLowerConstant_def {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (k ρ : ℕ) :
    ksLowerConstant P k ρ =
      (k : ℝ) ^ (-(ρ : ℤ)) * ((Nat.choose (d + ρ - 1) ρ : ℝ) ^ (-(1 / 2 : ℝ))) *
        sInf ((fun η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
          Real.sqrt (∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag ρ,
            ‖MvPolynomial.eval (η.1 : Fin d → ℂ) (partialDeriv α P)‖ ^ 2)) '' Set.univ) := rfl

/-- When `1 ≤ d`, the continuous spherical jet norm squared
`η ↦ ∑_{|α| = ρ} ‖(∂^α P)(η)‖^2` attains its global minimum on the compact nonempty unit sphere
`S^{2d-1}`. -/
theorem exists_isMinOn_sphere_sum_norm_eval_partialDeriv_sq {d : ℕ} (hd : 1 ≤ d)
    (P : MvPolynomial (Fin d) ℂ) (ρ : ℕ) :
    ∃ η₀ : sphere (0 : EuclideanSpace ℂ (Fin d)) 1,
      IsMinOn (fun η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
        ∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag ρ,
          ‖MvPolynomial.eval (η.1 : Fin d → ℂ) (partialDeriv α P)‖ ^ 2) Set.univ η₀ := by
  have _ : ProperSpace (EuclideanSpace ℂ (Fin d)) :=
    FiniteDimensional.proper ℝ (EuclideanSpace ℂ (Fin d))
  have _ : CompactSpace (sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨η₀, _, hmin⟩ := isCompact_univ.exists_isMinOn (sphere_complex_nonempty hd)
    (continuous_sum_norm_eval_partialDeriv_sq P ρ).continuousOn
  exact ⟨η₀, hmin⟩

private lemma exists_isMinOn_sphere_sqrt_sum {d : ℕ} (hd : 1 ≤ d)
    (P : MvPolynomial (Fin d) ℂ) (ρ : ℕ) :
    ∃ η₀ : sphere (0 : EuclideanSpace ℂ (Fin d)) 1,
      sInf ((fun η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
        Real.sqrt (∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag ρ,
          ‖MvPolynomial.eval (η.1 : Fin d → ℂ) (partialDeriv α P)‖ ^ 2)) '' Set.univ) =
        Real.sqrt (∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag ρ,
          ‖MvPolynomial.eval (η₀.1 : Fin d → ℂ) (partialDeriv α P)‖ ^ 2) ∧
      ∀ η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1,
        Real.sqrt (∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag ρ,
          ‖MvPolynomial.eval (η₀.1 : Fin d → ℂ) (partialDeriv α P)‖ ^ 2) ≤
        Real.sqrt (∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag ρ,
          ‖MvPolynomial.eval (η.1 : Fin d → ℂ) (partialDeriv α P)‖ ^ 2) := by
  have _ : ProperSpace (EuclideanSpace ℂ (Fin d)) :=
    FiniteDimensional.proper ℝ (EuclideanSpace ℂ (Fin d))
  have _ : CompactSpace (sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  set g : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 → ℝ := fun η ↦
    Real.sqrt (∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag ρ,
      ‖MvPolynomial.eval (η.1 : Fin d → ℂ) (partialDeriv α P)‖ ^ 2)
  obtain ⟨η₀, _, hmin⟩ := isCompact_univ.exists_isMinOn (sphere_complex_nonempty hd)
    (continuous_sqrt_sum_norm_eval_partialDeriv_sq P ρ).continuousOn
  have hbdd : BddBelow (g '' Set.univ) := ⟨g η₀, by rintro _ ⟨η, -, rfl⟩; exact hmin (mem_univ η)⟩
  have heq : sInf (g '' Set.univ) = g η₀ :=
    le_antisymm (csInf_le hbdd ⟨η₀, mem_univ η₀, rfl⟩)
      ((le_csInf_iff hbdd ((sphere_complex_nonempty hd).image g)).mpr
        (by rintro _ ⟨η, -, rfl⟩; exact hmin (mem_univ η)))
  exact ⟨η₀, heq, fun η ↦ hmin (mem_univ η)⟩

/-- `ksLowerConstant P k ρ` is always nonnegative. -/
theorem ksLowerConstant_nonneg {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (k ρ : ℕ) :
    0 ≤ ksLowerConstant P k ρ := by
  rw [ksLowerConstant_def]
  have hsInf : 0 ≤ sInf ((fun η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      Real.sqrt (∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag ρ,
        ‖MvPolynomial.eval (η.1 : Fin d → ℂ) (partialDeriv α P)‖ ^ 2)) '' Set.univ) :=
    Real.sInf_nonneg (by rintro _ ⟨η, -, rfl⟩; exact Real.sqrt_nonneg _)
  have hk_nn : 0 ≤ (k : ℝ) ^ (-(ρ : ℤ)) := zpow_nonneg (Nat.cast_nonneg k) _
  have hch_nn : 0 ≤ (Nat.choose (d + ρ - 1) ρ : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  positivity

/-- Strict positivity of `ksLowerConstant P k ρ` when `1 ≤ d`, `1 ≤ k`, and the partial derivatives
`{∂^α P : |α| = ρ}` have no common nonzero zero in `ℂ^d`. -/
theorem ksLowerConstant_pos {d k ρ : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {P : MvPolynomial (Fin d) ℂ}
    (hzero : ¬ ∃ c : EuclideanSpace ℂ (Fin d), c ≠ 0 ∧
      ∀ α : Fin d →₀ ℕ, α.degree = ρ →
        MvPolynomial.eval (c : Fin d → ℂ) (partialDeriv α P) = 0) :
    0 < ksLowerConstant P k ρ := by
  obtain ⟨η₀, hsInf_eq, _⟩ := exists_isMinOn_sphere_sqrt_sum hd P ρ
  rw [ksLowerConstant_def, hsInf_eq]
  have hk_pos : 0 < (k : ℝ) ^ (-(ρ : ℤ)) := zpow_pos (by exact_mod_cast hk) _
  have hch_pos : 0 < (Nat.choose (d + ρ - 1) ρ : ℝ) ^ (-(1 / 2 : ℝ)) := by
    refine Real.rpow_pos_of_pos ?_ _
    exact_mod_cast Nat.choose_pos (by omega)
  have hη₀_ne : (η₀ : EuclideanSpace ℂ (Fin d)) ≠ 0 := by
    intro h0
    have hn := norm_eq_of_mem_sphere η₀
    rw [h0, norm_zero] at hn
    norm_num at hn
  have hex : ∃ α : Fin d →₀ ℕ, α.degree = ρ ∧
      MvPolynomial.eval (η₀.1 : Fin d → ℂ) (partialDeriv α P) ≠ 0 := by
    by_contra! hall
    exact hzero ⟨η₀.1, hη₀_ne, hall⟩
  obtain ⟨α₀, hα₀_deg, hα₀_ne⟩ := hex
  have hα₀_mem : α₀ ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag ρ :=
    Finset.mem_finsuppAntidiag.mpr ⟨(Finsupp.degree_eq_sum α₀).symm.trans hα₀_deg,
      Finset.subset_univ _⟩
  have hsum_pos : 0 < ∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag ρ,
      ‖MvPolynomial.eval (η₀.1 : Fin d → ℂ) (partialDeriv α P)‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨α₀, hα₀_mem, sq_pos_of_pos (norm_pos_iff.mpr hα₀_ne)⟩
  have hsqrt_pos : 0 < Real.sqrt (∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag ρ,
      ‖MvPolynomial.eval (η₀.1 : Fin d → ℂ) (partialDeriv α P)‖ ^ 2) :=
    Real.sqrt_pos.mpr hsum_pos
  positivity

private lemma integrable_sphere_norm_eval_sq {d : ℕ} (Q : MvPolynomial (Fin d) ℂ) :
    Integrable (fun η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      ‖MvPolynomial.eval (η.1 : Fin d → ℂ) Q‖ ^ 2)
      (volume : Measure (EuclideanSpace ℂ (Fin d))).toSphere := by
  have _ : ProperSpace (EuclideanSpace ℂ (Fin d)) :=
    FiniteDimensional.proper ℝ (EuclideanSpace ℂ (Fin d))
  have _ : CompactSpace (sphere (0 : EuclideanSpace ℂ (Fin d)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hcont : Continuous (fun η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      ‖MvPolynomial.eval (η.1 : Fin d → ℂ) Q‖ ^ 2) :=
    (((continuous_eval_complex_euclidean Q).comp continuous_subtype_val).norm).pow 2
  exact hcont.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma fischerNorm_mul_ge_ksLowerConstant_of_deg_zero {d : ℕ} (hd : 1 ≤ d)
    {P : MvPolynomial (Fin d) ℂ} (hP : P.IsHomogeneous 0) (f : MvPolynomial (Fin d) ℂ) :
    ksLowerConstant P 0 0 * MvPolynomial.fischerNorm f ≤ MvPolynomial.fischerNorm (P * f) := by
  have hPC : P = MvPolynomial.C (P.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      (Nat.eq_zero_of_le_zero hP.totalDegree_le)
  set c := P.coeff 0
  rw [hPC]
  let η₁ : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 := (sphere_complex_nonempty hd).some
  have hcard0 : ((Finset.univ : Finset (Fin d)).finsuppAntidiag 0).card = 1 := by
    rw [card_finsuppAntidiag_fin d 0, Nat.choose_zero_right]
  have hchoose0 : (Nat.choose (d + 0 - 1) 0 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by simp
  have hsInf_le : sInf ((fun η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
      Real.sqrt (∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag 0,
        ‖MvPolynomial.eval (η.1 : Fin d → ℂ) (partialDeriv α (MvPolynomial.C c))‖ ^ 2)) ''
          Set.univ) ≤ ‖c‖ := by
    obtain ⟨_, hsInf_eq, hmin⟩ := exists_isMinOn_sphere_sqrt_sum hd (MvPolynomial.C c) 0
    rw [hsInf_eq]
    refine (hmin η₁).trans ?_
    have h0mem : (0 : Fin d →₀ ℕ) ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag 0 :=
      Finset.mem_finsuppAntidiag.mpr ⟨by simp, Finset.subset_univ _⟩
    have hset : (Finset.univ : Finset (Fin d)).finsuppAntidiag 0 = {0} := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard0
      rw [ha] at h0mem ⊢
      rw [Finset.mem_singleton.mp h0mem]
    rw [hset, Finset.sum_singleton, partialDeriv_zero, MvPolynomial.eval_C,
      Real.sqrt_sq (norm_nonneg c)]
  rw [ksLowerConstant_def, Int.ofNat_zero, neg_zero, zpow_zero, one_mul, hchoose0, one_mul,
    ← MvPolynomial.smul_eq_C_mul, MvPolynomial.fischerNorm_smul]
  exact mul_le_mul_of_nonneg_right hsInf_le (MvPolynomial.fischerNorm_nonneg f)

private lemma sum_fischerNorm_partialDeriv_mul_sq_le {d k ρ : ℕ}
    {P : MvPolynomial (Fin d) ℂ} (hP : P.IsHomogeneous k) (f : MvPolynomial (Fin d) ℂ) :
    (∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag ρ,
      MvPolynomial.fischerNorm (partialDeriv α P * f) ^ 2) ≤
      (Nat.choose (d + ρ - 1) ρ : ℝ) * ((k : ℝ) ^ (2 * ρ) *
        MvPolynomial.fischerNorm (P * f) ^ 2) := by
  set A := (Finset.univ : Finset (Fin d)).finsuppAntidiag ρ
  have hterm : ∀ α ∈ A, MvPolynomial.fischerNorm (partialDeriv α P * f) ^ 2 ≤
      (k : ℝ) ^ (2 * ρ) * MvPolynomial.fischerNorm (P * f) ^ 2 := by
    intro α hα
    have hα_deg : α.degree = ρ :=
      (Finsupp.degree_eq_sum α).trans (Finset.mem_finsuppAntidiag.mp hα).1
    have h1 := fischerNorm_partialDeriv_mul_le hP.totalDegree_le α f
    rw [hα_deg] at h1
    have hsq := pow_le_pow_left₀ (MvPolynomial.fischerNorm_nonneg _) h1 2
    rwa [mul_pow, ← pow_mul, mul_comm ρ 2] at hsq
  calc
    (∑ α ∈ A, MvPolynomial.fischerNorm (partialDeriv α P * f) ^ 2)
      ≤ ∑ _α ∈ A, (k : ℝ) ^ (2 * ρ) * MvPolynomial.fischerNorm (P * f) ^ 2 :=
          Finset.sum_le_sum hterm
    _ = (A.card : ℝ) * ((k : ℝ) ^ (2 * ρ) * MvPolynomial.fischerNorm (P * f) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Nat.choose (d + ρ - 1) ρ : ℝ) * ((k : ℝ) ^ (2 * ρ) *
          MvPolynomial.fischerNorm (P * f) ^ 2) := by
          rw [card_finsuppAntidiag_fin d ρ]

/-- Core sufficiency lower bound in positive dimension: for any `1 ≤ d`, `ρ ≤ k`, homogeneous
degree-`k` polynomial `P`, and homogeneous degree-`m` polynomial `f`,
`ksLowerConstant P k ρ * (m + d) ^ ((k - ρ) / 2) * ‖f‖_a ≤ ‖P * f‖_a`. -/
theorem fischerNorm_mul_ge_ksLowerConstant_of_pos_dim {d k ρ : ℕ} (hd : 1 ≤ d)
    {P : MvPolynomial (Fin d) ℂ} (hP : P.IsHomogeneous k) (hρ : ρ ≤ k)
    (m : ℕ) (f : MvPolynomial (Fin d) ℂ) (hf : f.IsHomogeneous m) :
    ksLowerConstant P k ρ * ((m + d : ℝ) ^ (((k - ρ : ℕ) : ℝ) / 2)) *
      MvPolynomial.fischerNorm f ≤ MvPolynomial.fischerNorm (P * f) := by
  rcases eq_or_ne k 0 with rfl | hk_ne
  · obtain rfl : ρ = 0 := Nat.eq_zero_of_le_zero hρ
    simpa using fischerNorm_mul_ge_ksLowerConstant_of_deg_zero hd hP f
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne
    obtain ⟨η₀, hsInf_eq, hmin⟩ := exists_isMinOn_sphere_sqrt_sum hd P ρ
    set A := (Finset.univ : Finset (Fin d)).finsuppAntidiag ρ
    set C_sph : ℝ := ∑ α ∈ A, ‖MvPolynomial.eval (η₀.1 : Fin d → ℂ) (partialDeriv α P)‖ ^ 2
    have hC_sph_nn : 0 ≤ C_sph := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsInf_sq : sInf ((fun η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
        Real.sqrt (∑ α ∈ A,
          ‖MvPolynomial.eval (η.1 : Fin d → ℂ) (partialDeriv α P)‖ ^ 2)) '' Set.univ) ^ 2 =
        C_sph := by
      rw [hsInf_eq, Real.sq_sqrt hC_sph_nn]
    have hpt_min : ∀ η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1,
        C_sph ≤ ∑ α ∈ A, ‖MvPolynomial.eval (η.1 : Fin d → ℂ) (partialDeriv α P)‖ ^ 2 := by
      intro η
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hmin η) 2
      rwa [Real.sq_sqrt hC_sph_nn,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
    have hint_f := integrable_sphere_norm_eval_sq f
    have hint_prod : ∀ α ∈ A, Integrable (fun η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
        ‖MvPolynomial.eval (η.1 : Fin d → ℂ) (partialDeriv α P * f)‖ ^ 2)
        (volume : Measure (EuclideanSpace ℂ (Fin d))).toSphere :=
      fun α _ ↦ integrable_sphere_norm_eval_sq (partialDeriv α P * f)
    have hsph_ineq : C_sph *
        (∫ η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1,
          ‖MvPolynomial.eval (η.1 : Fin d → ℂ) f‖ ^ 2
          ∂(volume : Measure (EuclideanSpace ℂ (Fin d))).toSphere) ≤
        ∑ α ∈ A, ∫ η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1,
          ‖MvPolynomial.eval (η.1 : Fin d → ℂ) (partialDeriv α P * f)‖ ^ 2
          ∂(volume : Measure (EuclideanSpace ℂ (Fin d))).toSphere := by
      rw [← integral_const_mul, ← integral_finsetSum A hint_prod]
      refine integral_mono (hint_f.const_mul C_sph) (integrable_finsetSum A hint_prod)
        fun η ↦ ?_
      dsimp only
      have hsum_eq : (∑ α ∈ A,
          ‖MvPolynomial.eval (η.1 : Fin d → ℂ) (partialDeriv α P * f)‖ ^ 2) =
          (∑ α ∈ A, ‖MvPolynomial.eval (η.1 : Fin d → ℂ) (partialDeriv α P)‖ ^ 2) *
            ‖MvPolynomial.eval (η.1 : Fin d → ℂ) f‖ ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [map_mul, norm_mul, mul_pow]
      rw [hsum_eq]
      exact mul_le_mul_of_nonneg_right (hpt_min η) (sq_nonneg _)
    have hsum_polar : 2 * Real.pi ^ d *
        (∑ α ∈ A, MvPolynomial.fischerNorm (partialDeriv α P * f) ^ 2) =
        Real.Gamma ((k - ρ + m : ℕ) + d : ℝ) *
          ∑ α ∈ A, ∫ η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1,
            ‖MvPolynomial.eval (η.1 : Fin d → ℂ) (partialDeriv α P * f)‖ ^ 2
            ∂(volume : Measure (EuclideanSpace ℂ (Fin d))).toSphere := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hα_deg : α.degree = ρ :=
        (Finsupp.degree_eq_sum α).trans (Finset.mem_finsuppAntidiag.mp hα).1
      have hhom_prod : (partialDeriv α P * f).IsHomogeneous (k - ρ + m) := by
        simpa [hα_deg] using (IsHomogeneous.partialDeriv hP α).mul hf
      exact two_mul_pi_pow_mul_fischerNorm_sq_eq_gamma_mul_integral_toSphere hd hhom_prod
    have hf_polar := two_mul_pi_pow_mul_fischerNorm_sq_eq_gamma_mul_integral_toSphere hd hf
    have hmd_pos : 0 < (m + d : ℝ) := by positivity
    have hgamma_le : (m + d : ℝ) ^ (k - ρ) * Real.Gamma (m + d : ℝ) ≤
        Real.Gamma ((k - ρ + m : ℕ) + d : ℝ) := by
      have heq_arg : ((k - ρ + m : ℕ) + d : ℝ) = (m + d : ℝ) + ((k - ρ : ℕ) : ℝ) := by
        push_cast; ring
      rw [heq_arg]
      exact pow_mul_gamma_le_gamma_add_nat hmd_pos (k - ρ)
    have hpi_pos : 0 < 2 * Real.pi ^ d := by positivity
    have hsum_fischer_ge : C_sph * (m + d : ℝ) ^ (k - ρ) * MvPolynomial.fischerNorm f ^ 2 ≤
        ∑ α ∈ A, MvPolynomial.fischerNorm (partialDeriv α P * f) ^ 2 := by
      have hscaled : (2 * Real.pi ^ d) *
          (C_sph * (m + d : ℝ) ^ (k - ρ) * MvPolynomial.fischerNorm f ^ 2) ≤
          2 * Real.pi ^ d * ∑ α ∈ A, MvPolynomial.fischerNorm (partialDeriv α P * f) ^ 2 := by
        calc
          (2 * Real.pi ^ d) * (C_sph * (m + d : ℝ) ^ (k - ρ) * MvPolynomial.fischerNorm f ^ 2)
            = C_sph * (m + d : ℝ) ^ (k - ρ) * (2 * Real.pi ^ d * MvPolynomial.fischerNorm f ^ 2) :=
                by ring
          _ = ((m + d : ℝ) ^ (k - ρ) * Real.Gamma (m + d : ℝ)) *
                (C_sph * ∫ η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1,
                  ‖MvPolynomial.eval (η.1 : Fin d → ℂ) f‖ ^ 2
                  ∂(volume : Measure (EuclideanSpace ℂ (Fin d))).toSphere) := by
                rw [hf_polar]; ring
          _ ≤ Real.Gamma ((k - ρ + m : ℕ) + d : ℝ) *
                (∑ α ∈ A, ∫ η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1,
                  ‖MvPolynomial.eval (η.1 : Fin d → ℂ) (partialDeriv α P * f)‖ ^ 2
                  ∂(volume : Measure (EuclideanSpace ℂ (Fin d))).toSphere) := by
                refine mul_le_mul hgamma_le hsph_ineq ?_ ?_
                · exact mul_nonneg hC_sph_nn (integral_nonneg fun _ ↦ sq_nonneg _)
                · exact Real.Gamma_nonneg_of_nonneg (by positivity)
          _ = 2 * Real.pi ^ d * ∑ α ∈ A, MvPolynomial.fischerNorm (partialDeriv α P * f) ^ 2 :=
                hsum_polar.symm
      exact le_of_mul_le_mul_left hscaled hpi_pos
    have hsum_fischer_le := sum_fischerNorm_partialDeriv_mul_sq_le (ρ := ρ) hP f
    have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk1
    have hch_pos : 0 < (Nat.choose (d + ρ - 1) ρ : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hC1_sq : ksLowerConstant P k ρ ^ 2 =
        (k : ℝ) ^ (-(2 * (ρ : ℤ))) * (Nat.choose (d + ρ - 1) ρ : ℝ)⁻¹ * C_sph := by
      rw [ksLowerConstant_def, mul_pow, mul_pow, hsInf_sq, ← zpow_natCast, ← zpow_mul]
      have hrpow_sq : ((Nat.choose (d + ρ - 1) ρ : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 =
          (Nat.choose (d + ρ - 1) ρ : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hch_pos.le,
          show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      rw [hrpow_sq]
      have hexp : -(ρ : ℤ) * ((2 : ℕ) : ℤ) = -(2 * (ρ : ℤ)) := by push_cast; ring
      rw [hexp]
    have hrpow_md_sq : ((m + d : ℝ) ^ (((k - ρ : ℕ) : ℝ) / 2)) ^ 2 = (m + d : ℝ) ^ (k - ρ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hmd_pos.le,
        show (((k - ρ : ℕ) : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((k - ρ : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have hsq_final : (ksLowerConstant P k ρ * ((m + d : ℝ) ^ (((k - ρ : ℕ) : ℝ) / 2)) *
        MvPolynomial.fischerNorm f) ^ 2 ≤ MvPolynomial.fischerNorm (P * f) ^ 2 := by
      rw [mul_pow, mul_pow, hC1_sq, hrpow_md_sq]
      have hzpow_cancel : (k : ℝ) ^ (-(2 * (ρ : ℤ))) * (k : ℝ) ^ (2 * ρ) = 1 := by
        rw [← zpow_natCast (k : ℝ) (2 * ρ), ← zpow_add₀ hk_pos.ne']
        simp
      have hcomb := hsum_fischer_ge.trans hsum_fischer_le
      calc
        ((k : ℝ) ^ (-(2 * (ρ : ℤ))) * (Nat.choose (d + ρ - 1) ρ : ℝ)⁻¹ * C_sph) *
            (m + d : ℝ) ^ (k - ρ) * MvPolynomial.fischerNorm f ^ 2
          = ((k : ℝ) ^ (-(2 * (ρ : ℤ))) * (Nat.choose (d + ρ - 1) ρ : ℝ)⁻¹) *
              (C_sph * (m + d : ℝ) ^ (k - ρ) * MvPolynomial.fischerNorm f ^ 2) := by ring
        _ ≤ ((k : ℝ) ^ (-(2 * (ρ : ℤ))) * (Nat.choose (d + ρ - 1) ρ : ℝ)⁻¹) *
              ((Nat.choose (d + ρ - 1) ρ : ℝ) * ((k : ℝ) ^ (2 * ρ) *
                MvPolynomial.fischerNorm (P * f) ^ 2)) := by
              refine mul_le_mul_of_nonneg_left hcomb ?_
              positivity [zpow_nonneg hk_pos.le (-(2 * (ρ : ℤ)))]
        _ = ((Nat.choose (d + ρ - 1) ρ : ℝ)⁻¹ * (Nat.choose (d + ρ - 1) ρ : ℝ)) *
              ((k : ℝ) ^ (-(2 * (ρ : ℤ))) * (k : ℝ) ^ (2 * ρ)) *
              MvPolynomial.fischerNorm (P * f) ^ 2 := by ring
        _ = MvPolynomial.fischerNorm (P * f) ^ 2 := by
              rw [inv_mul_cancel₀ hch_pos.ne', hzpow_cancel, one_mul, one_mul]
    exact (abs_le_of_sq_le_sq' hsq_final (MvPolynomial.fischerNorm_nonneg (P * f))).2

/-- Explicit $(m + d)^{(k - \rho)/2}$ apolar product norm lower bound for any nonzero homogeneous
polynomial `P` of degree `k` with `ρ < k`:
`ksLowerConstant P k ρ * (m + d) ^ ((k - ρ) / 2) * ‖f‖_a ≤ ‖P * f‖_a`. -/
theorem fischerNorm_mul_ge_ksLowerConstant {d k ρ : ℕ}
    {P : MvPolynomial (Fin d) ℂ} (hP0 : P ≠ 0) (hP : P.IsHomogeneous k) (hρ : ρ < k)
    (m : ℕ) (f : MvPolynomial (Fin d) ℂ) (hf : f.IsHomogeneous m) :
    ksLowerConstant P k ρ * ((m + d : ℝ) ^ (((k - ρ : ℕ) : ℝ) / 2)) *
      MvPolynomial.fischerNorm f ≤ MvPolynomial.fischerNorm (P * f) := by
  have hd : 1 ≤ d := nonempty_fin_of_isHomogeneous_ne_zero hP hP0 (by omega)
  exact fischerNorm_mul_ge_ksLowerConstant_of_pos_dim hd hP hρ.le m f hf

/-- **Sufficiency part of the main Khavinson–Shapiro bound**: if `P : MvPolynomial (Fin d) ℂ` is a
nonzero homogeneous polynomial of degree `k`, `ρ < k`, and `{∂^α P : |α| = ρ}` has no common
nonzero zero in `ℂ^d`, then `0 < ksLowerConstant P k ρ` and for all `m` and all homogeneous
degree-`m` polynomials `f`,
`ksLowerConstant P k ρ * (m + d) ^ ((k - ρ) / 2) * ‖f‖_a ≤ ‖P * f‖_a`. -/
theorem ksLowerConstant_pos_and_fischerNorm_mul_ge {d k ρ : ℕ}
    {P : MvPolynomial (Fin d) ℂ} (hP0 : P ≠ 0) (hP : P.IsHomogeneous k) (hρ : ρ < k)
    (hzero : ¬ ∃ c : EuclideanSpace ℂ (Fin d), c ≠ 0 ∧
      ∀ α : Fin d →₀ ℕ, α.degree = ρ →
        MvPolynomial.eval (c : Fin d → ℂ) (partialDeriv α P) = 0) :
    0 < ksLowerConstant P k ρ ∧
      ∀ (m : ℕ) (f : MvPolynomial (Fin d) ℂ), f.IsHomogeneous m →
        ksLowerConstant P k ρ * ((m + d : ℝ) ^ (((k - ρ : ℕ) : ℝ) / 2)) *
          MvPolynomial.fischerNorm f ≤ MvPolynomial.fischerNorm (P * f) := by
  have hk : 1 ≤ k := by omega
  have hd : 1 ≤ d := nonempty_fin_of_isHomogeneous_ne_zero hP hP0 hk
  exact ⟨ksLowerConstant_pos hd hk hzero, fun m f hf ↦
    fischerNorm_mul_ge_ksLowerConstant_of_pos_dim hd hP hρ.le m f hf⟩

/-- Explicit formula and lower bound for the squared Khavinson–Shapiro constant: when `1 ≤ d`,
`1 ≤ k`, and `ρ ≤ k`, `ksLowerConstant P k ρ ^ 2` equals the minimum over `η ∈ S^{2d-1}` of
`k ^ (-2 * ρ) * ((d + ρ - 1).choose ρ)⁻¹ * ∑_{|α| = ρ} ‖(∂^α P)(η)‖^2`, and satisfies
`ksLowerConstant P k ρ ^ 2 * m ^ (k - ρ) * ‖q‖_a^2 ≤ ‖P * q‖_a^2` for every homogeneous degree-`m`
polynomial `q`. -/
theorem ksLowerConstant_sq_eq_and_fischerNorm_mul_sq_ge {d k ρ : ℕ} (hd : 1 ≤ d)
    {P : MvPolynomial (Fin d) ℂ} (hP : P.IsHomogeneous k) (hk : 1 ≤ k) (hρ : ρ ≤ k) :
    ksLowerConstant P k ρ ^ 2 =
      sInf ((fun η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 ↦
        (k : ℝ) ^ (-(2 * (ρ : ℤ))) * ((Nat.choose (d + ρ - 1) ρ : ℝ)⁻¹) *
          ∑ α ∈ (Finset.univ : Finset (Fin d)).finsuppAntidiag ρ,
            ‖MvPolynomial.eval (η.1 : Fin d → ℂ) (partialDeriv α P)‖ ^ 2) '' Set.univ) ∧
    ∀ (m : ℕ) (q : MvPolynomial (Fin d) ℂ), q.IsHomogeneous m →
      ksLowerConstant P k ρ ^ 2 * (m : ℝ) ^ (k - ρ) * MvPolynomial.fischerNorm q ^ 2 ≤
        MvPolynomial.fischerNorm (P * q) ^ 2 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨η₀, hsInf_eq, hmin⟩ := exists_isMinOn_sphere_sqrt_sum hd P ρ
    set A := (Finset.univ : Finset (Fin d)).finsuppAntidiag ρ
    set pref : ℝ := (k : ℝ) ^ (-(2 * (ρ : ℤ))) * (Nat.choose (d + ρ - 1) ρ : ℝ)⁻¹
    have hk_pos : 0 < (k : ℝ) := by exact_mod_cast hk
    have hch_pos : 0 < (Nat.choose (d + ρ - 1) ρ : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hpref_nn : 0 ≤ pref := by positivity [zpow_nonneg hk_pos.le (-(2 * (ρ : ℤ)))]
    have hlhs : ksLowerConstant P k ρ ^ 2 =
        pref * ∑ α ∈ A, ‖MvPolynomial.eval (η₀.1 : Fin d → ℂ) (partialDeriv α P)‖ ^ 2 := by
      rw [ksLowerConstant_def, mul_pow, mul_pow, hsInf_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← zpow_natCast, ← zpow_mul]
      have hrpow_sq : ((Nat.choose (d + ρ - 1) ρ : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 =
          (Nat.choose (d + ρ - 1) ρ : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hch_pos.le,
          show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      rw [hrpow_sq]
      dsimp only [pref]
      have hexp : -(ρ : ℤ) * ((2 : ℕ) : ℤ) = -(2 * (ρ : ℤ)) := by push_cast; ring
      rw [hexp]
    rw [hlhs]
    set g : sphere (0 : EuclideanSpace ℂ (Fin d)) 1 → ℝ := fun η ↦
      pref * ∑ α ∈ A, ‖MvPolynomial.eval (η.1 : Fin d → ℂ) (partialDeriv α P)‖ ^ 2
    have hg_min : ∀ η : sphere (0 : EuclideanSpace ℂ (Fin d)) 1, g η₀ ≤ g η := by
      intro η
      refine mul_le_mul_of_nonneg_left ?_ hpref_nn
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hmin η) 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
    have hbdd : BddBelow (g '' Set.univ) := ⟨g η₀, by rintro _ ⟨η, -, rfl⟩; exact hg_min η⟩
    exact (le_antisymm (csInf_le hbdd ⟨η₀, mem_univ η₀, rfl⟩)
      ((le_csInf_iff hbdd ((sphere_complex_nonempty hd).image g)).mpr
        (by rintro _ ⟨η, -, rfl⟩; exact hg_min η))).symm
  · intro m q hq
    have h1 := fischerNorm_mul_ge_ksLowerConstant_of_pos_dim hd hP hρ m q hq
    have hnn_lhs : 0 ≤ ksLowerConstant P k ρ * ((m + d : ℝ) ^ (((k - ρ : ℕ) : ℝ) / 2)) *
        MvPolynomial.fischerNorm q :=
      mul_nonneg (mul_nonneg (ksLowerConstant_nonneg P k ρ) (Real.rpow_nonneg (by positivity) _))
        (MvPolynomial.fischerNorm_nonneg q)
    have hsq := pow_le_pow_left₀ hnn_lhs h1 2
    have hmd_pos : 0 < (m + d : ℝ) := by positivity
    have hrpow_md : ((m + d : ℝ) ^ (((k - ρ : ℕ) : ℝ) / 2)) ^ 2 = (m + d : ℝ) ^ (k - ρ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hmd_pos.le,
        show (((k - ρ : ℕ) : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((k - ρ : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [mul_pow, mul_pow, hrpow_md] at hsq
    refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans hsq
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact pow_le_pow_left₀ (Nat.cast_nonneg m) (by linarith [Nat.cast_nonneg (α := ℝ) d]) _

/-- **Sufficiency bound on the Khavinson–Shapiro exponent**: if `1 ≤ d`, `P` is homogeneous of
degree `k`, `ρ < k`, and `{∂^α P : |α| = ρ}` has no common nonzero complex zero in `ℂ^d`, then
`k - ρ ≤ khavinsonShapiroExponent P`. -/
theorem sub_le_khavinsonShapiroExponent_of_no_common_zero {d k ρ : ℕ} (hd : 1 ≤ d)
    {P : MvPolynomial (Fin d) ℂ} (hP : P.IsHomogeneous k) (hρ : ρ < k)
    (hzero : ¬ ∃ c : EuclideanSpace ℂ (Fin d), c ≠ 0 ∧
      ∀ α : Fin d →₀ ℕ, α.degree = ρ →
        MvPolynomial.eval (c : Fin d → ℂ) (partialDeriv α P) = 0) :
    k - ρ ≤ khavinsonShapiroExponent P := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    let j₀ : Fin d := ⟨0, hd⟩
    let c₀ : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single j₀ 1
    have hc₀ : c₀ ≠ 0 := by
      intro h0
      have hn : ‖c₀‖ = 1 := EuclideanSpace.orthonormal_single.1 j₀
      rw [h0, norm_zero] at hn
      norm_num at hn
    exact hzero ⟨c₀, hc₀, fun α _ ↦ by simp⟩
  rw [le_khavinsonShapiroExponent_iff hd hP hP0]
  have hk1 : 1 ≤ k := by omega
  refine ⟨ksLowerConstant P k ρ, ksLowerConstant_pos hd hk1 hzero, fun m q hq ↦ ?_⟩
  refine (mul_le_mul_of_nonneg_right ?_ (MvPolynomial.fischerNorm_nonneg q)).trans
    (fischerNorm_mul_ge_ksLowerConstant_of_pos_dim hd hP hρ.le m q hq)
  refine mul_le_mul_of_nonneg_left ?_ (ksLowerConstant_nonneg P k ρ)
  exact Real.rpow_le_rpow (Nat.cast_nonneg m)
    (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by positivity)

/-- **Sufficiency bound for the extremal lower product $I_m^a(P)$**: if `P` is a nonzero
homogeneous polynomial of degree `k`, `ρ < k`, and `{∂^α P : |α| = ρ}` has no common nonzero
complex zero in `ℂ^d`, then there exists `C₁ > 0` such that
`C₁ * √(m ^ (k - ρ)) ≤ apolarInfProduct m P` for all `m ≥ 1`. -/
theorem exists_apolarInfProduct_ge_of_no_common_zero {d k ρ : ℕ}
    {P : MvPolynomial (Fin d) ℂ} (hP0 : P ≠ 0) (hP : P.IsHomogeneous k) (hρ : ρ < k)
    (hzero : ¬ ∃ c : EuclideanSpace ℂ (Fin d), c ≠ 0 ∧
      ∀ α : Fin d →₀ ℕ, α.degree = ρ →
        MvPolynomial.eval (c : Fin d → ℂ) (partialDeriv α P) = 0) :
    ∃ C₁ > 0, ∀ m : ℕ, m ≥ 1 → C₁ * Real.sqrt ((m : ℝ) ^ (k - ρ)) ≤ apolarInfProduct m P := by
  have hk1 : 1 ≤ k := Nat.one_le_of_lt hρ
  have hd : 1 ≤ d := nonempty_fin_of_isHomogeneous_ne_zero hP hP0 hk1
  refine ⟨ksLowerConstant P k ρ, ksLowerConstant_pos hd hk1 hzero, fun m hm ↦ ?_⟩
  rw [le_apolarInfProduct_iff hd]
  intro f hf hnorm
  have h1 := fischerNorm_mul_ge_ksLowerConstant_of_pos_dim hd hP hρ.le m f hf
  rw [hnorm, mul_one] at h1
  refine (mul_le_mul_of_nonneg_left ?_ (ksLowerConstant_nonneg P k ρ)).trans h1
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le, mul_one_div]
  exact Real.rpow_le_rpow hm_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by positivity)

end SufficiencyMain

end Papers.arxiv_2402_19153

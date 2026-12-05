module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahrad Mohammadzadeh, Juan David Guerra,
   Marco Bonizzato, Reihaneh Rabbany, Golnoosh Farnadi, "Hallucination Detox: Sensitivity
   Dropout (SenD) for Large Language Model Training", arXiv:2410.15460 (v5),
   https://arxiv.org/abs/2410.15460, DOI: https://doi.org/10.18653/v1/2025.acl-long.276.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15460.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.HilbertBasis

import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Parseval
import TauCeti.Analysis.Matrix.FunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Chebyshev Polynomials, Kernel Polynomial Method, and Efficient EigenScore Integral

Formalizes Appendix B.1, Appendix B.2, and Appendix B.4 of Mohammadzadeh et al.
(`arXiv:2410.15460v5`):

1. Chebyshev polynomials of the first kind `T_m`, the normalized Chebyshev weight `T_m^*`,
   three-term recurrence, orthogonality on `[-1, 1]`, expansion coefficients, and exact
   agreement with `chebyshevReprCoeff` on
   polynomials of degree `≤ M`.
2. Density of States (DOS) moments `d_m = N⁻¹ trace(T_m(H))`, exact
   polynomial KPM reconstruction, uniform Chebyshev truncation error bound for `cfc f H` and
   `eigenScore hH`.
3. `L²(measureT)` membership and Chebyshev Hilbert-basis expansion of `log` supported on `(0, 1]`
   (`logUnit`), establishing `c_m = ∫_0^1 log(λ) T_m^*(λ) dλ`.
4. Explicit counterexamples for three Appendix B discrepancies: omitting the `m = 0` term in
   `main.tex:698`, multiplying `∑_{m=0}^M d_m c_m` by an extra `K⁻¹` in
   `\label{equation:final_ees}` (`main.tex:789`), and claiming Chebyshev orthogonality on `[0, 1]`
   in `main.tex:772`.

## Main declarations

- `Papers.arxiv_2410_15460.chebyshevWeightStar`,
  `Papers.arxiv_2410_15460.chebyshevStarIntegrand`: Normalized Chebyshev basis functions and
  weighted integrands `T_m^*`.
- `Papers.arxiv_2410_15460.integral_chebyshevStarIntegrand_mul_T`,
  `Papers.arxiv_2410_15460.integral_T_mul_chebyshevStarIntegrand`,
  `chebyshev_recurrence_eval`: Orthogonality on `[-1, 1]` and three-term recurrence.
- `Papers.arxiv_2410_15460.chebyshevCoeff`,
  `Papers.arxiv_2410_15460.chebyshevCoeff_poly_eq_chebyshevReprCoeff`: Chebyshev expansion
  coefficients.
- `Papers.arxiv_2410_15460.kpmMoment`,
  `Papers.arxiv_2410_15460.kpmMoment_eq_inv_card_mul_trace_aeval`,
  `Papers.arxiv_2410_15460.integral_spectralMeasure_poly_eq_sum_chebyshevCoeff_mul_kpmMoment`:
  KPM DOS moments and exact polynomial spectral integration.
- `Papers.arxiv_2410_15460.abs_inv_card_trace_cfc_sub_kpmSum_le`,
  `Papers.arxiv_2410_15460.abs_eigenScore_sub_kpmSum_le`: Uniform KPM approximation error bounds.
- `Papers.arxiv_2410_15460.logUnit`, `Papers.arxiv_2410_15460.memLp_logUnit_measureT`,
  `Papers.arxiv_2410_15460.chebyshevCoeff_logUnit_eq_integral_Ioc_zero_one`,
  `Papers.arxiv_2410_15460.hasSum_chebyshevT_expansion_logUnit`: `L²(measureT)` expansion of
  `log` on `(0, 1]`.
- `Papers.arxiv_2410_15460.kpm_omitting_zero_term_counterexample`,
  `Papers.arxiv_2410_15460.ees_extra_inv_card_counterexample`,
  `Papers.arxiv_2410_15460.chebyshev_not_orthogonal_on_zero_one`: Appendix B discrepancy
  counterexamples.

## Source correspondence

Formalizes Appendix B.1 (`appendix:chebyshev`, `main.tex:650-678`), Appendix B.2
(`appendix:dos`, `main.tex:680-704`), the matrix recurrence in Appendix B.3
(`section:stochastic`, `main.tex:716-720`), and Appendix B.4 (`section:integral_calculation`,
`main.tex:725-790`) of `main.tex` (`arXiv:2410.15460v5`).

## Formalization notes

1. `main.tex:698` writes `\mu^{\approx}(\lambda) = \sum_{m=1}^{\infty} d_m T^*_m(\lambda)` starting
   at `m = 1` instead of `m = 0` (unlike `main.tex:675, 740, 789`), which yields `0` instead of `1`
   on `p = 1`, `H = I_2`.
2. `main.tex:772` invokes Chebyshev orthogonality on `[0, 1]` (and drops the `*` weight on the
   right-hand side), whereas Chebyshev polynomials are orthogonal on `[-1, 1]` and
   `∫_0^1 T_0(x) T_1^*(x) dx = 2 / π ≠ 0`; extending `log` by `0` on `[-1, 0]` (`logUnit`)
   recovers `c_m = ∫_0^1 log(λ) T_m^*(λ) dλ` via `[-1, 1]` orthogonality.
3. `main.tex:789` (`equation:final_ees`) writes `(1 / K) ∑_{m=0}^M d_m c_m` even though
   `d_m = (1 / K) trace(T_m(H))` (`main.tex:699`) already includes the `1 / K` normalization factor,
   dividing the true integral by an extra factor of `K`.
-/

public section

namespace Papers.arxiv_2410_15460

open scoped BigOperators Polynomial ENNReal Topology
open Matrix MeasureTheory Filter

section ChebyshevOrthogonality

/-- Normalized Chebyshev polynomial `(chebyshevTNormSq m)⁻¹ * T_m(x)` with respect to the
Chebyshev measure `Polynomial.Chebyshev.measureT`. -/
noncomputable def chebyshevWeightStar (m : ℕ) (x : ℝ) : ℝ :=
  (TauCeti.chebyshevTNormSq m)⁻¹ * (Polynomial.Chebyshev.T ℝ m).eval x

lemma chebyshevWeightStar_def (m : ℕ) :
    chebyshevWeightStar m =
      fun x ↦ (TauCeti.chebyshevTNormSq m)⁻¹ * (Polynomial.Chebyshev.T ℝ m).eval x := by
  rfl

@[simp]
lemma chebyshevWeightStar_apply (m : ℕ) (x : ℝ) :
    chebyshevWeightStar m x =
      (TauCeti.chebyshevTNormSq m)⁻¹ * (Polynomial.Chebyshev.T ℝ m).eval x := by
  rfl

/-- Weighted Chebyshev basis function
`T_m^*(x) = (2 / ((1 + δ_{0m}) π √(1 - x^2))) T_m(x)` (`main.tex:656, 701, 746`). -/
noncomputable def chebyshevStarIntegrand (m : ℕ) (x : ℝ) : ℝ :=
  (TauCeti.chebyshevTNormSq m)⁻¹ * (Real.sqrt (1 - x ^ 2))⁻¹ *
    (Polynomial.Chebyshev.T ℝ m).eval x

lemma chebyshevStarIntegrand_def (m : ℕ) :
    chebyshevStarIntegrand m =
      fun x ↦ (TauCeti.chebyshevTNormSq m)⁻¹ * (Real.sqrt (1 - x ^ 2))⁻¹ *
        (Polynomial.Chebyshev.T ℝ m).eval x := by
  rfl

@[simp]
lemma chebyshevStarIntegrand_apply (m : ℕ) (x : ℝ) :
    chebyshevStarIntegrand m x =
      (TauCeti.chebyshevTNormSq m)⁻¹ * (Real.sqrt (1 - x ^ 2))⁻¹ *
        (Polynomial.Chebyshev.T ℝ m).eval x := by
  rfl

/-- Explicit Kronecker-delta form `(chebyshevTNormSq m)⁻¹ = 2 / ((1 + δ_{0m}) * π)` matching
`main.tex:656, 701`. -/
theorem inv_chebyshevTNormSq_eq (m : ℕ) :
    (TauCeti.chebyshevTNormSq m)⁻¹ =
      2 / ((1 + (if m = 0 then (1 : ℝ) else 0)) * Real.pi) := by
  by_cases hm : m = 0
  · subst hm
    rw [TauCeti.chebyshevTNormSq_zero]
    simp only [↓reduceIte]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    norm_num
  · rw [TauCeti.chebyshevTNormSq_of_ne_zero hm]
    simp only [hm, ↓reduceIte, add_zero, one_mul]
    rw [inv_div]

theorem chebyshevStarIntegrand_eq_chebyshevWeightStar_mul (m : ℕ) (x : ℝ) :
    chebyshevStarIntegrand m x = chebyshevWeightStar m x * (Real.sqrt (1 - x ^ 2))⁻¹ := by
  rw [chebyshevStarIntegrand_apply, chebyshevWeightStar_apply]
  ring

theorem chebyshevStarIntegrand_eq_paper_form (m : ℕ) (x : ℝ) :
    chebyshevStarIntegrand m x =
      (2 / ((1 + (if m = 0 then (1 : ℝ) else 0)) * Real.pi * Real.sqrt (1 - x ^ 2))) *
        (Polynomial.Chebyshev.T ℝ m).eval x := by
  rw [chebyshevStarIntegrand_apply, inv_chebyshevTNormSq_eq m]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Orthogonality of `chebyshevWeightStar m` against `T_n` under `Polynomial.Chebyshev.measureT`. -/
theorem integral_chebyshevWeightStar_mul_T_measureT (m n : ℕ) :
    ∫ x, chebyshevWeightStar m x * (Polynomial.Chebyshev.T ℝ n).eval x
      ∂Polynomial.Chebyshev.measureT = if m = n then 1 else 0 := by
  have hmul :
      (fun x ↦ chebyshevWeightStar m x * (Polynomial.Chebyshev.T ℝ n).eval x) =
        fun x ↦ (TauCeti.chebyshevTNormSq m)⁻¹ *
          ((Polynomial.Chebyshev.T ℝ m).eval x * (Polynomial.Chebyshev.T ℝ n).eval x) := by
    ext x
    rw [chebyshevWeightStar_apply]
    ring
  rw [hmul, MeasureTheory.integral_const_mul,
    TauCeti.integral_eval_T_real_mul_eval_T_real_measureT_eq_ite m n]
  by_cases hmn : m = n
  · subst hmn
    simp [inv_mul_cancel₀ (TauCeti.chebyshevTNormSq_ne_zero m)]
  · simp [hmn]

/-- **Chebyshev orthogonality on `[-1, 1]`** (`\label{equation:cheb_orthogonality}`,
`main.tex:656`): `∫_{-1}^1 T_m^*(x) T_n(x) dx = δ_{mn}`. -/
theorem integral_chebyshevStarIntegrand_mul_T (m n : ℕ) :
    ∫ x in (-1 : ℝ)..1, chebyshevStarIntegrand m x * (Polynomial.Chebyshev.T ℝ n).eval x =
      if m = n then 1 else 0 := by
  rw [← integral_chebyshevWeightStar_mul_T_measureT m n, Polynomial.Chebyshev.integral_measureT]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [chebyshevStarIntegrand_eq_chebyshevWeightStar_mul, Real.sqrt_inv]
  ring

/-- Symmetric form of `\label{equation:cheb_orthogonality}` (`main.tex:656`):
`∫_{-1}^1 T_m(x) T_n^*(x) dx = δ_{mn}`. -/
theorem integral_T_mul_chebyshevStarIntegrand (m n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (Polynomial.Chebyshev.T ℝ m).eval x * chebyshevStarIntegrand n x =
      if m = n then 1 else 0 := by
  have hcomm :
      (fun x ↦ (Polynomial.Chebyshev.T ℝ m).eval x * chebyshevStarIntegrand n x) =
        fun x ↦ chebyshevStarIntegrand n x * (Polynomial.Chebyshev.T ℝ m).eval x := by
    ext x
    ring
  rw [hcomm, integral_chebyshevStarIntegrand_mul_T n m]
  by_cases hmn : m = n
  · simp [hmn]
  · simp [hmn, Ne.symm hmn]

/-- Three-term Chebyshev recurrence (`\label{equation:cheb_recurrence}`, `main.tex:669`):
`T_{m+2}(x) = 2x T_{m+1}(x) - T_m(x)`. -/
theorem chebyshev_recurrence_eval (m : ℕ) (x : ℝ) :
    (Polynomial.Chebyshev.T ℝ (m + 2)).eval x =
      2 * x * (Polynomial.Chebyshev.T ℝ (m + 1)).eval x -
        (Polynomial.Chebyshev.T ℝ m).eval x := by
  rw [Polynomial.Chebyshev.T_add_two ℝ (m : ℤ)]
  simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    mul_assoc]

theorem chebyshev_recurrence_eval_of_one_le {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (Polynomial.Chebyshev.T ℝ (m + 1)).eval x =
      2 * x * (Polynomial.Chebyshev.T ℝ m).eval x -
        (Polynomial.Chebyshev.T ℝ (m - 1)).eval x := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  push_cast
  rw [add_assoc, show (1 : ℤ) + 1 = 2 from rfl, add_sub_cancel_right]
  exact chebyshev_recurrence_eval k x

/-- `m`-th Chebyshev expansion coefficient
`c_m = (chebyshevTNormSq m)⁻¹ * ∫ f(x) T_m(x) dμ_T(x)` (`\label{equation:cheb_expansion}`,
`main.tex:676-677`). -/
noncomputable def chebyshevCoeff (f : ℝ → ℝ) (m : ℕ) : ℝ :=
  (TauCeti.chebyshevTNormSq m)⁻¹ *
    ∫ x, f x * (Polynomial.Chebyshev.T ℝ m).eval x ∂Polynomial.Chebyshev.measureT

lemma chebyshevCoeff_def (f : ℝ → ℝ) (m : ℕ) :
    chebyshevCoeff f m =
      (TauCeti.chebyshevTNormSq m)⁻¹ *
        ∫ x, f x * (Polynomial.Chebyshev.T ℝ m).eval x ∂Polynomial.Chebyshev.measureT := by
  rfl

/-- Interval-integral formula `c_m = ∫_{-1}^1 f(x) T_m^*(x) dx` for `chebyshevCoeff`. -/
theorem chebyshevCoeff_eq_intervalIntegral (f : ℝ → ℝ) (m : ℕ) :
    chebyshevCoeff f m = ∫ x in (-1 : ℝ)..1, f x * chebyshevStarIntegrand m x := by
  rw [chebyshevCoeff_def, Polynomial.Chebyshev.integral_measureT,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [chebyshevStarIntegrand_apply, Real.sqrt_inv]
  ring

/-- Degree-zero Chebyshev coefficient `c_0 = π⁻¹ ∫_{-1}^1 f(x) / √(1 - x^2) dx`
(`main.tex:677`). -/
theorem chebyshevCoeff_zero_eq (f : ℝ → ℝ) :
    chebyshevCoeff f 0 =
      Real.pi⁻¹ * ∫ x in (-1 : ℝ)..1, f x * (Real.sqrt (1 - x ^ 2))⁻¹ := by
  rw [chebyshevCoeff_def, TauCeti.chebyshevTNormSq_zero, Polynomial.Chebyshev.integral_measureT]
  refine congr_arg (Real.pi⁻¹ * ·) (intervalIntegral.integral_congr fun x _ ↦ ?_)
  simp [Real.sqrt_inv]

/-- Positive-degree Chebyshev coefficient `c_m = (2 / π) ∫_{-1}^1 f(x) T_m(x) / √(1 - x^2) dx`
for `m ≠ 0` (`main.tex:676`). -/
theorem chebyshevCoeff_of_ne_zero (f : ℝ → ℝ) {m : ℕ} (hm : m ≠ 0) :
    chebyshevCoeff f m =
      (2 / Real.pi) *
        ∫ x in (-1 : ℝ)..1, f x * (Polynomial.Chebyshev.T ℝ m).eval x *
          (Real.sqrt (1 - x ^ 2))⁻¹ := by
  rw [chebyshevCoeff_def, TauCeti.chebyshevTNormSq_of_ne_zero hm, inv_div,
    Polynomial.Chebyshev.integral_measureT]
  refine congr_arg ((2 / Real.pi) * ·) (intervalIntegral.integral_congr fun x _ ↦ ?_)
  simp [Real.sqrt_inv]

/-- For any polynomial `p` of degree at most `M`, the integral Chebyshev coefficient
`chebyshevCoeff (fun x ↦ p.eval x) k` agrees with the algebraic Chebyshev basis coordinate
`Polynomial.Chebyshev.chebyshevReprCoeff M p hp k`. -/
theorem chebyshevCoeff_poly_eq_chebyshevReprCoeff (M : ℕ) (p : ℝ[X])
    (hp : p ∈ Polynomial.degreeLE ℝ M) (k : Fin (M + 1)) :
    chebyshevCoeff (fun x ↦ p.eval x) k.1 =
      Polynomial.Chebyshev.chebyshevReprCoeff M p hp k := by
  rw [chebyshevCoeff_def]
  have heval :
      (fun x ↦ p.eval x * (Polynomial.Chebyshev.T ℝ k.1).eval x) =
        fun x ↦ ∑ j : Fin (M + 1),
          Polynomial.Chebyshev.chebyshevReprCoeff M p hp j *
            ((Polynomial.Chebyshev.T ℝ j.1).eval x * (Polynomial.Chebyshev.T ℝ k.1).eval x) := by
    ext x
    rw [Polynomial.Chebyshev.eval_eq_sum_chebyshevReprCoeff_mul_eval_T hp x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heval, MeasureTheory.integral_finsetSum]
  · simp only [MeasureTheory.integral_const_mul,
      TauCeti.integral_eval_T_real_mul_eval_T_real_measureT_eq_ite _ k.1,
      ← Fin.ext_iff, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [mul_left_comm, inv_mul_cancel₀ (TauCeti.chebyshevTNormSq_ne_zero k.1), mul_one]
  · intro j _
    exact Polynomial.Chebyshev.integrable_measureT (by fun_prop)

/-- Exact finite Chebyshev expansion for polynomials of
degree `≤ M`. -/
theorem eval_poly_eq_sum_chebyshevCoeff_mul_T {M : ℕ} {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ M) (x : ℝ) :
    p.eval x =
      ∑ k : Fin (M + 1),
        chebyshevCoeff (fun y ↦ p.eval y) k.1 * (Polynomial.Chebyshev.T ℝ k.1).eval x := by
  rw [Polynomial.Chebyshev.eval_eq_sum_chebyshevReprCoeff_mul_eval_T hp x]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [chebyshevCoeff_poly_eq_chebyshevReprCoeff M p hp k]

end ChebyshevOrthogonality

section KPMMomentsAndApproximation

/-- `m`-th Chebyshev moment `d_m = ∫ T_m(λ) dμ(λ)` of the normalized spectral measure
`μ = H.spectralMeasure hH` (`\label{appendix:dos}`, `main.tex:699`). -/
noncomputable def kpmMoment {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (H : Matrix n n ℝ) (hH : H.IsHermitian) (m : ℕ) : ℝ :=
  ∫ x, (Polynomial.Chebyshev.T ℝ m).eval x ∂(H.spectralMeasure hH : Measure ℝ)

lemma kpmMoment_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (H : Matrix n n ℝ) (hH : H.IsHermitian) (m : ℕ) :
    kpmMoment H hH m =
      ∫ x, (Polynomial.Chebyshev.T ℝ m).eval x ∂(H.spectralMeasure hH : Measure ℝ) := by
  rfl

/-- Agreement between polynomial evaluation `Polynomial.aeval H p` and continuous functional
calculus `cfc (fun x ↦ p.eval x) H` for a real symmetric matrix `H`. -/
theorem aeval_eq_cfc_eval {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (hH : H.IsHermitian) (p : ℝ[X]) :
    Polynomial.aeval H p = cfc (fun x : ℝ ↦ p.eval x) H :=
  (cfc_polynomial p H hH.isSelfAdjoint).symm

/-- Eigenvalue average formula `d_m = N⁻¹ ∑_i T_m(λ_i)` for `kpmMoment`. -/
theorem kpmMoment_eq_inv_card_mul_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (H : Matrix n n ℝ) (hH : H.IsHermitian) (m : ℕ) :
    kpmMoment H hH m =
      ((Fintype.card n : ℕ) : ℝ)⁻¹ *
        ∑ i : n, (Polynomial.Chebyshev.T ℝ m).eval (hH.eigenvalues i) := by
  rw [kpmMoment_def,
    Matrix.integral_spectralMeasure H hH (fun x ↦ (Polynomial.Chebyshev.T ℝ m).eval x)]
  simp [smul_eq_mul]

/-- Normalized matrix trace formula `d_m = N⁻¹ trace(T_m(H))` (`main.tex:699`). -/
theorem kpmMoment_eq_inv_card_mul_trace_aeval {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (H : Matrix n n ℝ) (hH : H.IsHermitian) (m : ℕ) :
    kpmMoment H hH m =
      ((Fintype.card n : ℕ) : ℝ)⁻¹ *
        (Polynomial.aeval H (Polynomial.Chebyshev.T ℝ m)).trace := by
  rw [kpmMoment_def, aeval_eq_cfc_eval H hH (Polynomial.Chebyshev.T ℝ m)]
  exact integral_spectralMeasure_eq_inv_card_mul_trace_cfc H hH
    (fun x ↦ (Polynomial.Chebyshev.T ℝ m).eval x)

/-- Matrix Chebyshev recurrence (`main.tex:717-720`):
`T_{m+2}(H) = 2 H T_{m+1}(H) - T_m(H)`. -/
theorem aeval_chebyshev_recurrence {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℝ) (m : ℕ) :
    Polynomial.aeval H (Polynomial.Chebyshev.T ℝ (m + 2)) =
      2 * H * Polynomial.aeval H (Polynomial.Chebyshev.T ℝ (m + 1)) -
        Polynomial.aeval H (Polynomial.Chebyshev.T ℝ m) := by
  rw [Polynomial.Chebyshev.T_add_two ℝ (m : ℤ)]
  simp [map_sub, map_mul, map_ofNat, Polynomial.aeval_X, mul_assoc]

/-- Exact KPM moment reconstruction for any polynomial `p` of degree at most `M`:
`∫ p(λ) dμ(λ) = ∑_{m=0}^M c_m d_m`. -/
theorem integral_spectralMeasure_poly_eq_sum_chebyshevCoeff_mul_kpmMoment
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (H : Matrix n n ℝ) (hH : H.IsHermitian) {M : ℕ} {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ M) :
    ∫ x, p.eval x ∂(H.spectralMeasure hH : Measure ℝ) =
      ∑ m : Fin (M + 1), chebyshevCoeff (fun x ↦ p.eval x) m.1 * kpmMoment H hH m.1 := by
  rw [Matrix.integral_spectralMeasure H hH (fun x ↦ p.eval x)]
  simp only [smul_eq_mul]
  have hsum :
      (∑ i : n, p.eval (hH.eigenvalues i)) =
        ∑ i : n, ∑ m : Fin (M + 1),
          chebyshevCoeff (fun x ↦ p.eval x) m.1 *
            (Polynomial.Chebyshev.T ℝ m.1).eval (hH.eigenvalues i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact eval_poly_eq_sum_chebyshevCoeff_mul_T hp (hH.eigenvalues i)
  rw [hsum, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [kpmMoment_eq_inv_card_mul_sum_eigenvalues H hH m.1, ← Finset.mul_sum,
    ← mul_assoc, mul_comm ((Fintype.card n : ℝ)⁻¹), mul_assoc]

theorem integral_spectralMeasure_poly_eq_inv_card_mul_trace_aeval
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (H : Matrix n n ℝ) (hH : H.IsHermitian) (p : ℝ[X]) :
    ∫ x, p.eval x ∂(H.spectralMeasure hH : Measure ℝ) =
      ((Fintype.card n : ℕ) : ℝ)⁻¹ * (Polynomial.aeval H p).trace := by
  rw [aeval_eq_cfc_eval H hH p]
  exact integral_spectralMeasure_eq_inv_card_mul_trace_cfc H hH (fun x ↦ p.eval x)

theorem inv_card_mul_trace_aeval_poly_eq_sum_chebyshevCoeff_mul_kpmMoment
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (H : Matrix n n ℝ) (hH : H.IsHermitian) {M : ℕ} {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ M) :
    ((Fintype.card n : ℕ) : ℝ)⁻¹ * (Polynomial.aeval H p).trace =
      ∑ m : Fin (M + 1), chebyshevCoeff (fun x ↦ p.eval x) m.1 * kpmMoment H hH m.1 := by
  rw [← integral_spectralMeasure_poly_eq_inv_card_mul_trace_aeval H hH p,
    integral_spectralMeasure_poly_eq_sum_chebyshevCoeff_mul_kpmMoment H hH hp]

/-- **KPM Uniform Approximation Error Bound**: if a Chebyshev polynomial sum
`∑_{m=0}^M c_m T_m(λ)` approximates `f(λ)` within `η` at every eigenvalue `λ_i` of `H`,
then the KPM estimate `∑_{m=0}^M c_m d_m` approximates `N⁻¹ trace(f(H))` within `η`. -/
theorem abs_inv_card_trace_cfc_sub_kpmSum_le
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (H : Matrix n n ℝ) (hH : H.IsHermitian) {M : ℕ} (f : ℝ → ℝ) (c : Fin (M + 1) → ℝ) {η : ℝ}
    (happrox : ∀ i : n,
      |f (hH.eigenvalues i) -
        ∑ m : Fin (M + 1), c m * (Polynomial.Chebyshev.T ℝ m.1).eval (hH.eigenvalues i)| ≤ η) :
    |((Fintype.card n : ℕ) : ℝ)⁻¹ * (cfc f H).trace -
        ∑ m : Fin (M + 1), c m * kpmMoment H hH m.1| ≤ η := by
  have htr : (cfc f H).trace = ∑ i : n, f (hH.eigenvalues i) := by
    simpa using Matrix.IsHermitian.trace_cfc hH f
  have hkpm :
      ∑ m : Fin (M + 1), c m * kpmMoment H hH m.1 =
        ((Fintype.card n : ℕ) : ℝ)⁻¹ *
          ∑ i : n, ∑ m : Fin (M + 1),
            c m * (Polynomial.Chebyshev.T ℝ m.1).eval (hH.eigenvalues i) := by
    calc
      ∑ m : Fin (M + 1), c m * kpmMoment H hH m.1
        = ∑ m : Fin (M + 1), ∑ i : n,
            ((Fintype.card n : ℕ) : ℝ)⁻¹ *
              (c m * (Polynomial.Chebyshev.T ℝ m.1).eval (hH.eigenvalues i)) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [kpmMoment_eq_inv_card_mul_sum_eigenvalues H hH m.1, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = ((Fintype.card n : ℕ) : ℝ)⁻¹ *
            ∑ i : n, ∑ m : Fin (M + 1),
              c m * (Polynomial.Chebyshev.T ℝ m.1).eval (hH.eigenvalues i) := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
  have hdiff :
      ((Fintype.card n : ℕ) : ℝ)⁻¹ * (cfc f H).trace -
          ∑ m : Fin (M + 1), c m * kpmMoment H hH m.1 =
        ((Fintype.card n : ℕ) : ℝ)⁻¹ *
          ∑ i : n, (f (hH.eigenvalues i) -
            ∑ m : Fin (M + 1), c m * (Polynomial.Chebyshev.T ℝ m.1).eval (hH.eigenvalues i)) := by
    rw [htr, hkpm, ← mul_sub, ← Finset.sum_sub_distrib]
  have hcard_ne : ((Fintype.card n : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  calc
    ((Fintype.card n : ℕ) : ℝ)⁻¹ *
        |∑ i : n, (f (hH.eigenvalues i) -
          ∑ m : Fin (M + 1), c m * (Polynomial.Chebyshev.T ℝ m.1).eval (hH.eigenvalues i))|
      ≤ ((Fintype.card n : ℕ) : ℝ)⁻¹ *
          ∑ i : n, |f (hH.eigenvalues i) -
            ∑ m : Fin (M + 1), c m * (Polynomial.Chebyshev.T ℝ m.1).eval (hH.eigenvalues i)| := by
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ ((Fintype.card n : ℕ) : ℝ)⁻¹ * ∑ _i : n, η := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ happrox i)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = η := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hcard_ne, one_mul]

/-- **EigenScore KPM Approximation Error Bound**: for a positive definite matrix `H`, if
`∑_{m=0}^M c_m T_m(λ)` approximates `log(λ)` within `η` on the eigenvalues of `H`, then
`∑_{m=0}^M c_m d_m` approximates `eigenScore hH` within `η`. -/
theorem abs_eigenScore_sub_kpmSum_le
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℝ} (hH : H.PosDef) {M : ℕ} (c : Fin (M + 1) → ℝ) {η : ℝ}
    (happrox : ∀ i : n,
      |Real.log (hH.isHermitian.eigenvalues i) -
        ∑ m : Fin (M +
          1), c m * (Polynomial.Chebyshev.T ℝ m.1).eval (hH.isHermitian.eigenvalues i)| ≤
        η) :
    |eigenScore hH - ∑ m : Fin (M + 1), c m * kpmMoment H hH.isHermitian m.1| ≤ η := by
  rw [eigenScore_eq_inv_card_mul_trace_cfc_log hH]
  exact abs_inv_card_trace_cfc_sub_kpmSum_le H hH.isHermitian Real.log c happrox

/-- Spectral-interval corollary of `abs_eigenScore_sub_kpmSum_le`: if all eigenvalues of `H`
lie in `[a, b]` with `0 < a` and `∑_{m=0}^M c_m T_m(x)` approximates `log x` uniformly within `η`
on `[a, b]`, then `∑_{m=0}^M c_m d_m` approximates `eigenScore hH` within `η`. -/
theorem abs_eigenScore_sub_kpmSum_le_of_mem_Icc
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℝ} (hH : H.PosDef) {a b η : ℝ} (_ha : 0 < a)
    (heig : ∀ i : n, hH.isHermitian.eigenvalues i ∈ Set.Icc a b) {M : ℕ} (c : Fin (M + 1) → ℝ)
    (happrox : ∀ x ∈ Set.Icc a b,
      |Real.log x - ∑ m : Fin (M + 1), c m * (Polynomial.Chebyshev.T ℝ m.1).eval x| ≤ η) :
    |eigenScore hH - ∑ m : Fin (M + 1), c m * kpmMoment H hH.isHermitian m.1| ≤ η :=
  abs_eigenScore_sub_kpmSum_le hH c fun i ↦ happrox (hH.isHermitian.eigenvalues i) (heig i)

end KPMMomentsAndApproximation

section LogUnitChebyshevExpansion

/-- Extension of `log` to `ℝ` supported on `(0, ∞)` (and in particular on `(0, 1]` inside
`[-1, 1]`): `logUnit x = Real.log x` for `0 < x` and `0` otherwise. -/
noncomputable def logUnit (x : ℝ) : ℝ :=
  if 0 < x then Real.log x else 0

lemma logUnit_def : logUnit = fun x ↦ if 0 < x then Real.log x else 0 := by
  rfl

lemma logUnit_apply (x : ℝ) : logUnit x = if 0 < x then Real.log x else 0 := by
  rfl

@[simp]
lemma logUnit_of_pos {x : ℝ} (hx : 0 < x) : logUnit x = Real.log x := by
  simp [logUnit_apply, hx]

@[simp]
lemma logUnit_of_nonpos {x : ℝ} (hx : x ≤ 0) : logUnit x = 0 := by
  simp [logUnit_apply, not_lt.mpr hx]

lemma measurable_logUnit : Measurable logUnit :=
  Real.measurable_log.ite measurableSet_Ioi measurable_const

private noncomputable def logSqAntideriv (x : ℝ) : ℝ :=
  x * ((Real.log x) ^ 2 - 2 * Real.log x + 2)

private lemma hasDerivAt_logSqAntideriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt logSqAntideriv ((Real.log x) ^ 2) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
  have hlog2 : HasDerivAt (fun t : ℝ ↦ (Real.log t) ^ 2) (2 * Real.log x ^ 1 * x⁻¹) x :=
    hlog.pow 2
  have h2log : HasDerivAt (fun t : ℝ ↦ 2 * Real.log t) (2 * x⁻¹) x := hlog.const_mul 2
  have hinner :
      HasDerivAt (fun t : ℝ ↦ (Real.log t) ^ 2 - 2 * Real.log t + 2)
        (2 * Real.log x ^ 1 * x⁻¹ - 2 * x⁻¹ + 0) x :=
    (hlog2.sub h2log).add (hasDerivAt_const x 2)
  have hprod := (hasDerivAt_id x).mul hinner
  refine hprod.congr_deriv ?_
  have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
  calc
    1 * ((Real.log x) ^ 2 - 2 * Real.log x + 2) +
        x * (2 * Real.log x ^ 1 * x⁻¹ - 2 * x⁻¹ + 0)
      = (Real.log x) ^ 2 - 2 * Real.log x + 2 + 2 * Real.log x * (x * x⁻¹) - 2 * (x * x⁻¹) := by
        ring
    _ = (Real.log x) ^ 2 := by
        rw [hxx]
        ring

private lemma tendsto_logSqAntideriv_nhdsGT_zero :
    Tendsto logSqAntideriv (𝓝[>] (0 : ℝ)) (𝓝 (logSqAntideriv 0)) := by
  have h0 : logSqAntideriv 0 = 0 := by simp [logSqAntideriv]
  rw [h0]
  have hhalf : Tendsto (fun x : ℝ ↦ Real.log x * x ^ (1 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
  have hsq : Tendsto (fun x : ℝ ↦ (Real.log x * x ^ (1 / 2 : ℝ)) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hhalf.pow 2
  have hone : Tendsto (fun x : ℝ ↦ Real.log x * x ^ (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have hlin : Tendsto (fun x : ℝ ↦ 2 * x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, id_eq] using
      ((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (2 : ℝ)).mono_left nhdsWithin_le_nhds
  have hcomb :
      Tendsto (fun x : ℝ ↦
        (Real.log x * x ^ (1 / 2 : ℝ)) ^ 2 - 2 * (Real.log x * x ^ (1 : ℝ)) + 2 * x)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hsq.sub (hone.const_mul 2)).add hlin
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxpos : 0 < x := hx
  have h1 : x ^ (1 : ℝ) = x := Real.rpow_one x
  have h2 : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
    rw [← Real.rpow_add hxpos]
    norm_num
  calc
    (Real.log x * x ^ (1 / 2 : ℝ)) ^ 2 - 2 * (Real.log x * x ^ (1 : ℝ)) + 2 * x
      = (Real.log x) ^ 2 * (x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) -
          2 * (Real.log x * x ^ (1 : ℝ)) + 2 * x := by ring
    _ = logSqAntideriv x := by
        rw [h1, h2]
        unfold logSqAntideriv
        ring

private lemma continuousOn_logSqAntideriv :
    ContinuousOn logSqAntideriv (Set.Icc (0 : ℝ) (1 / 2)) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hxpos
  · have hIci : ContinuousWithinAt logSqAntideriv (Set.Ici (0 : ℝ)) 0 := by
      have hins : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi (0 : ℝ)) := by
        ext y
        simp [le_iff_eq_or_lt, eq_comm]
      rw [hins, continuousWithinAt_insert_self]
      exact tendsto_logSqAntideriv_nhdsGT_zero
    exact hIci.mono Set.Icc_subset_Ici_self
  · exact (hasDerivAt_logSqAntideriv hxpos).continuousAt.continuousWithinAt

private lemma integrableOn_log_sq_Ioc_zero_half :
    IntegrableOn (fun x : ℝ ↦ (Real.log x) ^ 2) (Set.Ioc (0 : ℝ) (1 / 2)) :=
  intervalIntegral.integrableOn_deriv_of_nonneg continuousOn_logSqAntideriv
    (fun _ hx ↦ hasDerivAt_logSqAntideriv hx.1) (fun _ _ ↦ sq_nonneg _)

private lemma integrableOn_log_sq_mul_weight_Ioc_zero_half :
    IntegrableOn (fun x : ℝ ↦ (Real.log x) ^ 2 * (Real.sqrt (1 - x ^ 2))⁻¹)
      (Set.Ioc (0 : ℝ) (1 / 2)) := by
  have hb :
      ∀ᵐ x : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) (1 / 2))),
        ‖Real.sqrt ((1 - x ^ 2)⁻¹)‖ ≤ (2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have h1 : (1 / 4 : ℝ) ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt (1 - x ^ 2) :=
      h4 ▸ Real.sqrt_le_sqrt h1
    have hinv : (Real.sqrt (1 - x ^ 2))⁻¹ ≤ 2 := by
      have hpos : (0 : ℝ) < 1 / 2 := by norm_num
      simpa using inv_anti₀ hpos hsqrt
    rw [Real.sqrt_inv, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact hinv
  have hmul :
      IntegrableOn (fun x : ℝ ↦ Real.sqrt ((1 - x ^ 2)⁻¹) * (Real.log x) ^ 2)
        (Set.Ioc (0 : ℝ) (1 / 2)) :=
    integrableOn_log_sq_Ioc_zero_half.bdd_mul
      TauCeti.measurable_chebyshevWeight.aestronglyMeasurable hb
  refine hmul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioc
  dsimp only
  rw [Real.sqrt_inv, mul_comm]

private lemma integrableOn_log_sq_mul_weight_Ioc_half_one :
    IntegrableOn (fun x : ℝ ↦ (Real.log x) ^ 2 * (Real.sqrt (1 - x ^ 2))⁻¹)
      (Set.Ioc (1 / 2 : ℝ) 1) := by
  have hw : IntervalIntegrable (fun x : ℝ ↦ Real.sqrt ((1 - x ^ 2)⁻¹)) volume (1 / 2) 1 := by
    refine Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv.mono_set ?_
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc (by norm_num) le_rfl
  have hlog : ContinuousOn (fun x : ℝ ↦ (Real.log x) ^ 2) (Set.uIcc (1 / 2 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num)]
    refine (ContinuousOn.log continuousOn_id fun x hx ↦ ?_).pow 2
    simp only [id_eq]
    linarith [hx.1]
  have hint := hw.continuousOn_mul hlog
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at hint
  refine hint.congr_fun (fun x _ ↦ ?_) measurableSet_Ioc
  dsimp only
  rw [Real.sqrt_inv]

/-- `logUnit` belongs to `L²(Polynomial.Chebyshev.measureT)`. -/
theorem memLp_logUnit_measureT : MemLp logUnit 2 Polynomial.Chebyshev.measureT := by
  rw [memLp_two_iff_integrable_sq measurable_logUnit.aestronglyMeasurable,
    TauCeti.chebyshevMeasureT_eq_withDensity,
    integrable_withDensity_iff TauCeti.measurable_chebyshevWeight.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hIoc01 :
      IntegrableOn (fun x : ℝ ↦ (Real.log x) ^ 2 * (Real.sqrt (1 - x ^ 2))⁻¹)
        (Set.Ioc (0 : ℝ) 1) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    exact integrableOn_log_sq_mul_weight_Ioc_zero_half.union
      integrableOn_log_sq_mul_weight_Ioc_half_one
  have hIoc01_unit :
      IntegrableOn (fun x : ℝ ↦ logUnit x ^ 2 * (Real.sqrt (1 - x ^ 2))⁻¹)
        (Set.Ioc (0 : ℝ) 1) := by
    refine hIoc01.congr_fun (fun x hx ↦ ?_) measurableSet_Ioc
    dsimp only
    rw [logUnit_of_pos hx.1]
  have hIoc_neg1_0 :
      IntegrableOn (fun x : ℝ ↦ logUnit x ^ 2 * (Real.sqrt (1 - x ^ 2))⁻¹)
        (Set.Ioc (-1 : ℝ) 0) := by
    refine (integrableOn_zero (μ := volume) (s := Set.Ioc (-1 : ℝ) 0)).congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioc
    simp [hx.2]
  have hIoc_neg1_1 :
      IntegrableOn (fun x : ℝ ↦ logUnit x ^ 2 * (Real.sqrt (1 - x ^ 2))⁻¹)
        (Set.Ioc (-1 : ℝ) 1) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1)]
    exact hIoc_neg1_0.union hIoc01_unit
  refine hIoc_neg1_1.congr_fun (fun x _ ↦ ?_) measurableSet_Ioc
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sqrt_inv]

theorem integrable_logUnit_mul_T_measureT (m : ℕ) :
    Integrable (fun x ↦ logUnit x * (Polynomial.Chebyshev.T ℝ m).eval x)
      Polynomial.Chebyshev.measureT := by
  have hT : MemLp (fun x : ℝ ↦ (Polynomial.Chebyshev.T ℝ m).eval x) 2
      Polynomial.Chebyshev.measureT := by
    rw [memLp_two_iff_integrable_sq (Polynomial.Chebyshev.T ℝ m).continuous.aestronglyMeasurable]
    exact Polynomial.Chebyshev.integrable_measureT (by fun_prop)
  exact memLp_logUnit_measureT.integrable_mul hT

/-- **Efficient EigenScore Chebyshev Coefficient Formula** (`\label{equation:ees_main}`,
`main.tex:782`): for `logUnit` (equal to `log` on `(0, 1]` and `0` on `[-1, 0]`),
`chebyshevCoeff logUnit m = ∫_0^1 log(x) T_m^*(x) dx`. -/
theorem chebyshevCoeff_logUnit_eq_integral_Ioc_zero_one (m : ℕ) :
    chebyshevCoeff logUnit m = ∫ x in (0 : ℝ)..1, Real.log x * chebyshevStarIntegrand m x := by
  rw [chebyshevCoeff_eq_intervalIntegral logUnit m]
  have hint_all :
      IntegrableOn (fun x : ℝ ↦ logUnit x * chebyshevStarIntegrand m x)
        (Set.Ioc (-1 : ℝ) 1) := by
    have hint_m := integrable_logUnit_mul_T_measureT m
    rw [TauCeti.chebyshevMeasureT_eq_withDensity,
      integrable_withDensity_iff TauCeti.measurable_chebyshevWeight.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint_m
    have hsmul :
        IntegrableOn
          (fun x : ℝ ↦ (TauCeti.chebyshevTNormSq m)⁻¹ *
            (logUnit x * (Polynomial.Chebyshev.T ℝ m).eval x *
              (ENNReal.ofReal (Real.sqrt ((1 - x ^ 2)⁻¹))).toReal))
          (Set.Ioc (-1 : ℝ) 1) :=
      hint_m.const_mul (TauCeti.chebyshevTNormSq m)⁻¹
    refine hsmul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioc
    dsimp only
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sqrt_inv, chebyshevStarIntegrand_apply]
    ring
  have hint_left :
      IntervalIntegrable (fun x : ℝ ↦ logUnit x * chebyshevStarIntegrand m x) volume (-1) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine (integrableOn_zero (μ := volume) (s := Set.Ioc (-1 : ℝ) 0)).congr_fun
      (fun x hx ↦ ?_) measurableSet_Ioc
    simp [hx.2]
  have hint_right :
      IntervalIntegrable (fun x : ℝ ↦ logUnit x * chebyshevStarIntegrand m x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    exact hint_all.mono_set (Set.Ioc_subset_Ioc (by norm_num) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
  have hleft_zero :
      (∫ x in (-1 : ℝ)..0, logUnit x * chebyshevStarIntegrand m x) = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    simp [hx.2]
  have hright_eq :
      (∫ x in (0 : ℝ)..1, logUnit x * chebyshevStarIntegrand m x) =
        ∫ x in (0 : ℝ)..1, Real.log x * chebyshevStarIntegrand m x := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [logUnit_of_pos hx.1]
  rw [hleft_zero, zero_add, hright_eq]

/-- `L²(measureT)` representative of `logUnit`. -/
noncomputable def logUnitLp : MeasureTheory.Lp ℝ 2 Polynomial.Chebyshev.measureT :=
  memLp_logUnit_measureT.toLp logUnit

lemma logUnitLp_def : logUnitLp = memLp_logUnit_measureT.toLp logUnit := by
  rfl

theorem integral_normalizedChebyshevT_mul_logUnitLp (m : ℕ) :
    ∫ x : ℝ, TauCeti.normalizedChebyshevT m x * logUnitLp x ∂Polynomial.Chebyshev.measureT =
      Real.sqrt (TauCeti.chebyshevTNormSq m) * chebyshevCoeff logUnit m := by
  have hae :
      (fun x : ℝ ↦ TauCeti.normalizedChebyshevT m x * logUnitLp x)
        =ᵐ[Polynomial.Chebyshev.measureT]
      fun x : ℝ ↦ (Real.sqrt (TauCeti.chebyshevTNormSq m))⁻¹ *
        (logUnit x * (Polynomial.Chebyshev.T ℝ m).eval x) := by
    filter_upwards [memLp_logUnit_measureT.coeFn_toLp] with x hx
    rw [logUnitLp_def, hx, TauCeti.normalizedChebyshevT_def]
    ring
  rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_const_mul, chebyshevCoeff_def]
  have hs_pos : 0 < TauCeti.chebyshevTNormSq m := TauCeti.chebyshevTNormSq_pos m
  have hsqrt_ne : Real.sqrt (TauCeti.chebyshevTNormSq m) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  have hinv :
      (Real.sqrt (TauCeti.chebyshevTNormSq m))⁻¹ =
        Real.sqrt (TauCeti.chebyshevTNormSq m) * (TauCeti.chebyshevTNormSq m)⁻¹ := by
    calc
      (Real.sqrt (TauCeti.chebyshevTNormSq m))⁻¹
        = Real.sqrt (TauCeti.chebyshevTNormSq m) *
            (Real.sqrt (TauCeti.chebyshevTNormSq m) *
              Real.sqrt (TauCeti.chebyshevTNormSq m))⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
      _ = Real.sqrt (TauCeti.chebyshevTNormSq m) * (TauCeti.chebyshevTNormSq m)⁻¹ := by
          rw [Real.mul_self_sqrt hs_pos.le]
  rw [hinv, mul_assoc]

/-- **`L²(measureT)` Chebyshev expansion of `logUnit`** (`main.tex:765`) in the orthonormal
Chebyshev Hilbert basis `TauCeti.normalizedChebyshevTLp ℝ`. -/
theorem hasSum_chebyshevT_expansion_logUnit :
    HasSum
      (fun m : ℕ ↦
        (Real.sqrt (TauCeti.chebyshevTNormSq m) * chebyshevCoeff logUnit m) •
          TauCeti.normalizedChebyshevTLp ℝ m)
      logUnitLp := by
  have h := TauCeti.hasSum_chebyshevT_expansion (𝕜 := ℝ) logUnitLp
  simpa only [RCLike.algebraMap_eq_ofReal, RCLike.ofReal_real_eq_id, id_eq,
    integral_normalizedChebyshevT_mul_logUnitLp] using h

/-- Unnormalized `m`-th Chebyshev polynomial `T_m` as an element of `L²(measureT)`. -/
noncomputable def chebyshevTLp (m : ℕ) : MeasureTheory.Lp ℝ 2 Polynomial.Chebyshev.measureT :=
  Real.sqrt (TauCeti.chebyshevTNormSq m) • TauCeti.normalizedChebyshevTLp ℝ m

lemma chebyshevTLp_def (m : ℕ) :
    chebyshevTLp m =
      Real.sqrt (TauCeti.chebyshevTNormSq m) • TauCeti.normalizedChebyshevTLp ℝ m := by
  rfl

theorem coeFn_chebyshevTLp (m : ℕ) :
    (chebyshevTLp m : ℝ → ℝ) =ᵐ[Polynomial.Chebyshev.measureT]
      fun x : ℝ ↦ (Polynomial.Chebyshev.T ℝ m).eval x := by
  rw [chebyshevTLp_def]
  filter_upwards [MeasureTheory.Lp.coeFn_smul (Real.sqrt (TauCeti.chebyshevTNormSq m))
    (TauCeti.normalizedChebyshevTLp ℝ m), TauCeti.coeFn_normalizedChebyshevTLp (𝕜 := ℝ) m]
    with x hx1 hx2
  rw [hx1, Pi.smul_apply, hx2, TauCeti.normalizedChebyshevT_def]
  simp only [RCLike.algebraMap_eq_ofReal, RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul]
  exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (TauCeti.chebyshevTNormSq_pos m)).ne'

/-- **`L²(measureT)` Chebyshev expansion of `logUnit`** (`main.tex:765`):
`logUnitLp = ∑_{m=0}^∞ c_m T_m` in `L²(measureT)`, where `c_m = ∫_0^1 log(λ) T_m^*(λ) dλ`. -/
theorem hasSum_chebyshevCoeff_smul_chebyshevTLp_logUnit :
    HasSum (fun m : ℕ ↦ chebyshevCoeff logUnit m • chebyshevTLp m) logUnitLp := by
  refine hasSum_chebyshevT_expansion_logUnit.congr_fun fun m ↦ ?_
  rw [chebyshevTLp_def, mul_comm, mul_smul]

end LogUnitChebyshevExpansion

section AppendixBCounterexamples

/-- **Counterexample (`main.tex:698`)**: starting the KPM DOS expansion at `m = 1`
(`∑_{m=1}^M d_m c_m`) instead of `m = 0` omits the constant mode `d_0 c_0` and yields `0 ≠ 1`
for `p = 1`, `H = I_2` at every truncation order `M`. -/
theorem kpm_omitting_zero_term_counterexample (M : ℕ) :
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let hH : H.IsHermitian := Matrix.isHermitian_one
    let p : ℝ[X] := 1
    (∑ m : Fin M,
      kpmMoment H hH (m.1 + 1) * chebyshevCoeff (fun x ↦ p.eval x) (m.1 + 1)) ≠
      ∫ x, p.eval x ∂(H.spectralMeasure hH : Measure ℝ) := by
  intro H hH p
  have hcoeff : ∀ m : Fin M, chebyshevCoeff (fun x ↦ p.eval x) (m.1 + 1) = 0 := by
    intro m
    rw [chebyshevCoeff_def]
    have hint :
        (∫ x, p.eval x * (Polynomial.Chebyshev.T ℝ (m.1 + 1 : ℕ)).eval x
          ∂Polynomial.Chebyshev.measureT) = 0 := by
      have heq :
          (fun x : ℝ ↦ p.eval x * (Polynomial.Chebyshev.T ℝ (m.1 + 1 : ℕ)).eval x) =
            fun x : ℝ ↦ (Polynomial.Chebyshev.T ℝ (0 : ℕ)).eval x *
              (Polynomial.Chebyshev.T ℝ (m.1 + 1 : ℕ)).eval x := by
        ext x
        simp [p]
      rw [heq]
      exact Polynomial.Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne
        (Nat.succ_ne_zero m.1).symm
    rw [hint, mul_zero]
  have hsum :
      (∑ m : Fin M,
        kpmMoment H hH (m.1 + 1) * chebyshevCoeff (fun x ↦ p.eval x) (m.1 + 1)) = 0 := by
    simp [hcoeff]
  have hint_spec : ∫ x, p.eval x ∂(H.spectralMeasure hH : Measure ℝ) = 1 := by
    rw [Matrix.integral_spectralMeasure H hH (fun x ↦ p.eval x)]
    simp [p, smul_eq_mul]
  rw [hsum, hint_spec]
  norm_num

/-- **Counterexample (`equation:final_ees`, `main.tex:789` and `main.tex:303`)**:
multiplying `∑_{m=0}^M d_m c_m` by an extra `K⁻¹` when `d_m = K⁻¹ trace(T_m(H))` already
carries the `K⁻¹` normalization yields `1 / 2 ≠ 1` on `p = 1`, `H = I_2` (`K = 2`). -/
theorem ees_extra_inv_card_counterexample (M : ℕ) :
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let hH : H.IsHermitian := Matrix.isHermitian_one
    let p : ℝ[X] := 1
    ((Fintype.card (Fin 2) : ℕ) : ℝ)⁻¹ *
        (∑ m : Fin (M + 1),
          kpmMoment H hH m.1 * chebyshevCoeff (fun x ↦ p.eval x) m.1) ≠
      ∫ x, p.eval x ∂(H.spectralMeasure hH : Measure ℝ) := by
  intro H hH p
  have hp : p ∈ Polynomial.degreeLE ℝ M := by
    rw [Polynomial.mem_degreeLE]
    exact Polynomial.degree_one_le.trans (by exact_mod_cast Nat.zero_le M)
  have hcomm :
      (∑ m : Fin (M + 1),
        kpmMoment H hH m.1 * chebyshevCoeff (fun x ↦ p.eval x) m.1) =
        ∑ m : Fin (M + 1),
          chebyshevCoeff (fun x ↦ p.eval x) m.1 * kpmMoment H hH m.1 := by
    refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  have hint_spec : ∫ x, p.eval x ∂(H.spectralMeasure hH : Measure ℝ) = 1 := by
    rw [Matrix.integral_spectralMeasure H hH (fun x ↦ p.eval x)]
    simp [p, smul_eq_mul]
  rw [hcomm, ← integral_spectralMeasure_poly_eq_sum_chebyshevCoeff_mul_kpmMoment H hH hp,
    hint_spec]
  simp only [Fintype.card_fin]
  norm_num

/-- Exact half-interval integral `∫_0^1 T_0(x) T_1^*(x) dx = 2 / π`. -/
theorem integral_T_zero_mul_chebyshevStarIntegrand_one_Ioc_zero_one :
    ∫ x in (0 : ℝ)..1,
      (Polynomial.Chebyshev.T ℝ 0).eval x * chebyshevStarIntegrand 1 x = 2 / Real.pi := by
  have heq :
      (fun x : ℝ ↦ (Polynomial.Chebyshev.T ℝ 0).eval x * chebyshevStarIntegrand 1 x) =
        fun x : ℝ ↦ (2 / Real.pi) * (x * (Real.sqrt (1 - x ^ 2))⁻¹) := by
    ext x
    simp only [chebyshevStarIntegrand_apply, TauCeti.chebyshevTNormSq_of_ne_zero one_ne_zero,
      inv_div]
    simp
    ring
  rw [heq, intervalIntegral.integral_const_mul]
  have hcont : ContinuousOn (fun x : ℝ ↦ -Real.sqrt (1 - x ^ 2)) (Set.Icc (0 : ℝ) 1) := by
    fun_prop
  have hderiv :
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -Real.sqrt (1 - t ^ 2)) (x * (Real.sqrt (1 - x ^ 2))⁻¹) x := by
    intro x hx
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
      ((hasDerivAt_id x).pow 2).congr_deriv (by simp)
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * x) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub hpow).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2))
        ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2))) x :=
      h1.sqrt hpos.ne'
    refine h2.neg.congr_deriv ?_
    have hsqrt_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hsqrt_ne]
  have hint :
      IntervalIntegrable (fun x : ℝ ↦ x * (Real.sqrt (1 - x ^ 2))⁻¹) volume 0 1 := by
    have hw : IntervalIntegrable (fun x : ℝ ↦ Real.sqrt ((1 - x ^ 2)⁻¹)) volume 0 1 := by
      refine Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv.mono_set ?_
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (by norm_num) le_rfl
    have hmul := hw.continuousOn_mul (continuousOn_id (s := Set.uIcc (0 : ℝ) 1))
    refine hmul.congr fun x _ ↦ ?_
    simp [Real.sqrt_inv]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    hcont hderiv hint
  have hval : (-Real.sqrt (1 - (1 : ℝ) ^ 2)) - (-Real.sqrt (1 - (0 : ℝ) ^ 2)) = 1 := by
    norm_num
  rw [hftc, hval, mul_one]

/-- **Counterexample (`main.tex:772`)**: Chebyshev polynomials are NOT orthogonal on
`[0, 1]` with respect to `T_n^*(x)`: `∫_0^1 T_0(x) T_1^*(x) dx = 2 / π ≠ 0`. -/
theorem chebyshev_not_orthogonal_on_zero_one :
    ∫ x in (0 : ℝ)..1,
      (Polynomial.Chebyshev.T ℝ 0).eval x * chebyshevStarIntegrand 1 x ≠ 0 := by
  rw [integral_T_zero_mul_chebyshevStarIntegrand_one_Ioc_zero_one]
  exact div_ne_zero (by norm_num) Real.pi_ne_zero

end AppendixBCounterexamples

end Papers.arxiv_2410_15460

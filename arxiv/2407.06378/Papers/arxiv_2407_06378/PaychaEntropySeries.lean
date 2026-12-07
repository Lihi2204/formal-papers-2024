module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John E. Gough, Nina H. Amini, "An Exact
   Formula for Quantum Entropy Production along Quantum Trajectories", arXiv:2407.06378 (v2),
   https://arxiv.org/abs/2407.06378. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.SpectralFunction
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Papers.arxiv_2407_06378.PaychaFormula
public import Papers.arxiv_2407_06378.QubitProbe
public import Papers.arxiv_2407_06378.UnconditionalEntropy

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Paycha Entropy Series: Repaired Innovation Form, Trace Decomposition, and Convergence

Formalization of the Paycha series $\Sigma(\widehat{\rho})$ in Theorem `thm:main` (`main.tex`,
ll. 132–155), Section 4.2 (`main.tex`, ll. 620–673), and Section 5
(`main.tex`, ll. 681–696) of John E. Gough and Nina H. Amini, *An Exact Formula for Quantum
Entropy Production along Quantum Trajectories* (`arXiv:2407.06378v2`).

## Main declarations

- **Printed vs. repaired terms**: `sigmaPrintedTerm`, `sigmaRepairedTerm`,
  `sigmaRepairedTerm_eq_paychaRightTerm`, `sigmaRepairedTerm_eq_sigmaPrintedTerm_of_ne_zero_zero`,
  `sigmaRepairedTerm_zero_zero`.
- **Section 5 trace & monomial decomposition**: `sigmaPrintedTerm_trace_decomp`,
  `adIter_eq_sum_pow_mul_pow`, `trace_zpow_mul_adIter_mul_pow_mul_adIter_eq_sum`,
  `trace_zpow_mul_pow_mul_eq_sum_adIter`, `sigmaPrintedTerm_eq_sum_monomial_traces`.
- **Binomial identities, eigenbasis reduction & scalar series**:
  `sum_choose_neg_one_pow_div_add_one`, `sum_choose_div_add_one`,
  `sigmaRepairedTerm_eq_sum_eigenbasis`, `paychaRightTerm_trace_eq_sigmaRepairedTerm`,
  `sum_sigmaRepairedTerm_antidiagonal`, `hasSum_neg_pow_div_mul_add_one_add_two`.
- **Sharp convergence theorems**: `hasSum_antidiagonal_sigmaRepairedTerm` and
  `tsum_antidiagonal_sigmaRepairedTerm_eq` ($\lambda_{\max}(\rho) \le 2\lambda_{\min}(\rho)$);
  `summable_sigmaRepairedTerm` and `tsum_sigmaRepairedTerm_eq`
  ($\lambda_{\max}(\rho) \le \frac{3}{2}\lambda_{\min}(\rho)$).

Concrete `Fin 2` witnesses for Erratum #2 and Erratum #3 live in `PaychaEntropyWitnesses.lean`.

## Formalization Notes

- **Erratum #2 (`main.tex`, ll. 146–154, 641, 665–670)**: Omitting $-\lambda\rho$ inside
  $\mathrm{ad}_\rho^{k_i}(L\rho + \rho L^\ast - \lambda\rho)$ shifts the $(0, 0)$ term by
  $-\frac{1}{2}\eta\lambda^2$ (`sigmaRepairedTerm_zero_zero`), while `(k₁, k₂) ≠ (0, 0)` terms
  agree.
- **Erratum #3 (`main.tex`, ll. 147–154, 665–670)**: Antidiagonal convergence to the spectral
  Hessian rate requires $\lambda_{\max}(\rho) \le 2\lambda_{\min}(\rho)$, and unconditional
  `ℕ × ℕ` summability holds under $\lambda_{\max}(\rho) \le \frac{3}{2}\lambda_{\min}(\rho)$.
-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder NNReal
open scoped Topology

namespace Papers.arxiv_2407_06378

/-! ### Section 1: Printed and Repaired Paycha Entropy Series Terms -/

section SeriesTerms

/-- Printed $(k_1, k_2)$ term of $\Sigma(\rho)$ (`main.tex`, ll. 146–153)
omitting the $-\lambda\rho$ innovation drift term. -/
def sigmaPrintedTerm {s : Type*} [Fintype s] [DecidableEq s]
    (η : ℝ) (L ρ : Matrix s s ℂ) (k₁ k₂ : ℕ) : ℝ :=
  η * ((((k₁ + k₂).choose k₁ : ℝ) / (((k₁ + 1 : ℕ) : ℝ) * ((k₁ + k₂ + 2 : ℕ) : ℝ))) *
    RCLike.re ((-ρ⁻¹) ^ (k₁ + k₂ + 1) * adIter k₁ ρ (L * ρ + ρ * Lᴴ) *
      adIter k₂ ρ (L * ρ + ρ * Lᴴ)).trace)

theorem sigmaPrintedTerm_def {s : Type*} [Fintype s] [DecidableEq s] :
    (sigmaPrintedTerm (s := s)) = fun η L ρ k₁ k₂ ↦
      η * ((((k₁ + k₂).choose k₁ : ℝ) / (((k₁ + 1 : ℕ) : ℝ) * ((k₁ + k₂ + 2 : ℕ) : ℝ))) *
        RCLike.re ((-ρ⁻¹) ^ (k₁ + k₂ + 1) * adIter k₁ ρ (L * ρ + ρ * Lᴴ) *
          adIter k₂ ρ (L * ρ + ρ * Lᴴ)).trace) := by rfl

@[simp, grind =] theorem sigmaPrintedTerm_apply {s : Type*} [Fintype s] [DecidableEq s]
    (η : ℝ) (L ρ : Matrix s s ℂ) (k₁ k₂ : ℕ) :
    sigmaPrintedTerm η L ρ k₁ k₂ =
      η * ((((k₁ + k₂).choose k₁ : ℝ) / (((k₁ + 1 : ℕ) : ℝ) * ((k₁ + k₂ + 2 : ℕ) : ℝ))) *
        RCLike.re ((-ρ⁻¹) ^ (k₁ + k₂ + 1) * adIter k₁ ρ (L * ρ + ρ * Lᴴ) *
          adIter k₂ ρ (L * ρ + ρ * Lᴴ)).trace) := by rfl

/-- Repaired $(k_1, k_2)$ term of $\Sigma(\rho)$ retaining the full homodyne innovation
operator $L\rho + \rho L^\ast - \lambda\rho$. -/
def sigmaRepairedTerm {s : Type*} [Fintype s] [DecidableEq s]
    (η : ℝ) (L ρ : Matrix s s ℂ) (k₁ k₂ : ℕ) : ℝ :=
  η * ((((k₁ + k₂).choose k₁ : ℝ) / (((k₁ + 1 : ℕ) : ℝ) * ((k₁ + k₂ + 2 : ℕ) : ℝ))) *
    RCLike.re ((-ρ⁻¹) ^ (k₁ + k₂ + 1) *
      adIter k₁ ρ (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ) *
      adIter k₂ ρ (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ)).trace)

theorem sigmaRepairedTerm_def {s : Type*} [Fintype s] [DecidableEq s] :
    (sigmaRepairedTerm (s := s)) = fun η L ρ k₁ k₂ ↦
      η * ((((k₁ + k₂).choose k₁ : ℝ) / (((k₁ + 1 : ℕ) : ℝ) * ((k₁ + k₂ + 2 : ℕ) : ℝ))) *
        RCLike.re ((-ρ⁻¹) ^ (k₁ + k₂ + 1) *
          adIter k₁ ρ (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ) *
          adIter k₂ ρ (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ)).trace) := by rfl

@[simp, grind =] theorem sigmaRepairedTerm_apply {s : Type*} [Fintype s] [DecidableEq s]
    (η : ℝ) (L ρ : Matrix s s ℂ) (k₁ k₂ : ℕ) :
    sigmaRepairedTerm η L ρ k₁ k₂ =
      η * ((((k₁ + k₂).choose k₁ : ℝ) / (((k₁ + 1 : ℕ) : ℝ) * ((k₁ + k₂ + 2 : ℕ) : ℝ))) *
        RCLike.re ((-ρ⁻¹) ^ (k₁ + k₂ + 1) *
          adIter k₁ ρ (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ) *
          adIter k₂ ρ (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ)).trace) := by rfl

theorem isHermitian_repairedDiffusion {s : Type*} [Fintype s]
    (L : Matrix s s ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.IsHermitian) :
    (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, hρ.eq, add_comm (ρ * Lᴴ)]

private lemma commute_neg_inv_pow_self {s : Type*} [Fintype s] [DecidableEq s]
    {ρ : Matrix s s ℂ} (hρ : ρ.PosDef) (m : ℕ) : Commute ((-ρ⁻¹) ^ m) ρ := by
  have hdet : IsUnit ρ.det := (Matrix.isUnit_iff_isUnit_det ρ).mp hρ.isUnit
  have hc : Commute (-ρ⁻¹) ρ := by
    rw [Commute, SemiconjBy, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.nonsing_inv_mul ρ hdet, Matrix.mul_nonsing_inv ρ hdet]
  exact hc.pow_left m

private lemma adIter_sqrt_mul_adIter_sqrt {s : Type*} [Fintype s]
    {η : ℝ} (hη : 0 ≤ η) (ρ D : Matrix s s ℂ) (k₁ k₂ : ℕ) :
    adIter k₁ ρ ((Real.sqrt η : ℂ) • D) * adIter k₂ ρ ((Real.sqrt η : ℂ) • D) =
      (η : ℂ) • (adIter k₁ ρ D * adIter k₂ ρ D) := by
  have hsqrt : (Real.sqrt η : ℂ) * (Real.sqrt η : ℂ) = (η : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hη]
  rw [adIter_smul, adIter_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsqrt]

private lemma paychaRightTerm_negMulLog_trace {s : Type*} [Fintype s] [DecidableEq s]
    {η : ℝ} (hη : 0 ≤ η) (L : Matrix s s ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.PosDef) (k₁ k₂ : ℕ) :
    (paychaRightTerm (negMulLogTaylorCoeff (spectralCenter ρ)) (spectralCenter ρ) 2 ![k₁, k₂] ρ
      ((Real.sqrt η : ℂ) • (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ))).trace =
      ((η * (((k₁ + k₂).choose k₁ : ℝ) /
          (((k₁ + 1 : ℕ) : ℝ) * ((k₁ + k₂ + 2 : ℕ) : ℝ))) : ℝ) : ℂ) *
        ((-ρ⁻¹) ^ (k₁ + k₂ + 1) *
          adIter k₁ ρ (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ) *
          adIter k₂ ρ (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ)).trace := by
  set D : Matrix s s ℂ := L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ
  have hderiv : holomorphicDeriv (k₁ + k₂ + 2) (negMulLogTaylorCoeff (spectralCenter ρ))
      (spectralCenter ρ : ℂ) ρ =
      ((k₁ + k₂).factorial : ℂ) • ((-ρ⁻¹) ^ (k₁ + k₂ + 1)) :=
    holomorphicDeriv_add_two_negMulLogTaylorCoeff_eq (k₁ + k₂) hρ
      (spectralCenter_pos_of_posDef hρ) (abs_eigenvalue_sub_spectralCenter_lt hρ)
  have hfact : (k₁ + k₂).choose k₁ * (k₁.factorial * k₂.factorial) = (k₁ + k₂).factorial := by
    rw [← mul_assoc]
    simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k₁ k₂)
  have hden_ne : (((k₁ + 1) * (k₁ + k₂ + 2) * (k₁.factorial * k₂.factorial) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos k₁) (Nat.succ_pos (k₁ + k₂ + 1)))
      (Nat.mul_pos (Nat.factorial_pos k₁) (Nat.factorial_pos k₂))).ne'
  have hden_ne' : (((k₁ + 1 : ℕ) : ℝ) * ((k₁ + k₂ + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hcoeff :
      ((((k₁ + 1) * (k₁ + k₂ + 2) * (k₁.factorial * k₂.factorial) : ℕ) : ℝ)⁻¹ *
        η * ((k₁ + k₂).factorial : ℝ)) =
      η * (((k₁ + k₂).choose k₁ : ℝ) / (((k₁ + 1 : ℕ) : ℝ) * ((k₁ + k₂ + 2 : ℕ) : ℝ))) := by
    have hfc : ((k₁ + k₂).factorial : ℝ) =
        ((k₁ + k₂).choose k₁ : ℝ) * ((k₁.factorial : ℝ) * (k₂.factorial : ℝ)) := by
      exact_mod_cast hfact.symm
    rw [hfc]; push_cast; field_simp [hden_ne, hden_ne']
  have hsc :
      ((((k₁ + 1) * (k₁ + k₂ + 2) * (k₁.factorial * k₂.factorial) : ℕ) : ℂ)⁻¹) *
        (η : ℂ) * ((k₁ + k₂).factorial : ℂ) =
      ((η * (((k₁ + k₂).choose k₁ : ℝ) /
        (((k₁ + 1 : ℕ) : ℝ) * ((k₁ + k₂ + 2 : ℕ) : ℝ))) : ℝ) : ℂ) := by
    rw [← hcoeff]; push_cast; rfl
  rw [paychaRightTerm_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hderiv, adIter_sqrt_mul_adIter_sqrt hη ρ D k₁ k₂, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, Matrix.trace_smul,
    Matrix.trace_mul_comm (adIter k₁ ρ D * adIter k₂ ρ D) ((-ρ⁻¹) ^ (k₁ + k₂ + 1)),
    ← Matrix.mul_assoc ((-ρ⁻¹) ^ (k₁ + k₂ + 1)) (adIter k₁ ρ D) (adIter k₂ ρ D),
    hsc, smul_eq_mul]

/-- Link between `sigmaRepairedTerm` and the `n = 2` matrix Paycha term `paychaRightTerm`
evaluated on `negMulLogTaylorCoeff (spectralCenter ρ)` for `0 ≤ η` and `ρ.PosDef`. -/
theorem sigmaRepairedTerm_eq_paychaRightTerm {s : Type*} [Fintype s] [DecidableEq s]
    {η : ℝ} (hη : 0 ≤ η) (L : Matrix s s ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.PosDef) (k₁ k₂ : ℕ) :
    sigmaRepairedTerm η L ρ k₁ k₂ =
      RCLike.re (paychaRightTerm (negMulLogTaylorCoeff (spectralCenter ρ))
        (spectralCenter ρ) 2 ![k₁, k₂] ρ
        ((Real.sqrt η : ℂ) • (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ))).trace := by
  rw [paychaRightTerm_negMulLog_trace hη L hρ k₁ k₂,
    show ((η * (((k₁ + k₂).choose k₁ : ℝ) /
      (((k₁ + 1 : ℕ) : ℝ) * ((k₁ + k₂ + 2 : ℕ) : ℝ))) : ℝ) : ℂ) =
      RCLike.ofReal (η * (((k₁ + k₂).choose k₁ : ℝ) /
        (((k₁ + 1 : ℕ) : ℝ) * ((k₁ + k₂ + 2 : ℕ) : ℝ)))) from rfl,
    RCLike.re_ofReal_mul, sigmaRepairedTerm_apply]
  ring

/-- For positive-definite `ρ` and `(k₁, k₂) ≠ (0, 0)`, `sigmaRepairedTerm` equals
`sigmaPrintedTerm`. -/
theorem sigmaRepairedTerm_eq_sigmaPrintedTerm_of_ne_zero_zero {s : Type*} [Fintype s]
    [DecidableEq s] (η : ℝ) (L : Matrix s s ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.PosDef)
    {k₁ k₂ : ℕ} (hk : (k₁, k₂) ≠ (0, 0)) :
    sigmaRepairedTerm η L ρ k₁ k₂ = sigmaPrintedTerm η L ρ k₁ k₂ := by
  let S : Matrix s s ℂ := L * ρ + ρ * Lᴴ
  let c : ℂ := homodyneSignal L ρ
  have hsub (k : ℕ) (hkpos : 1 ≤ k) : adIter k ρ (S - c • ρ) = adIter k ρ S := by
    rw [sub_eq_add_neg, adIter_add, ← neg_smul, adIter_smul, adIter_self_of_pos ρ hkpos,
      smul_zero, add_zero]
  have htr_right {k : ℕ} (hkpos : 1 ≤ k) (X : Matrix s s ℂ) :
      ((-ρ⁻¹) ^ (k + 1) * adIter k ρ X * ρ).trace = 0 := by
    rw [Matrix.trace_mul_comm ((-ρ⁻¹) ^ (k + 1) * adIter k ρ X) ρ, ← Matrix.mul_assoc]
    exact trace_mul_adIter_of_commute
      ((Commute.refl ρ).mul_left (commute_neg_inv_pow_self hρ (k + 1))) X hkpos
  have htr_left {k : ℕ} (hkpos : 1 ≤ k) (X : Matrix s s ℂ) :
      ((-ρ⁻¹) ^ (k + 1) * ρ * adIter k ρ X).trace = 0 :=
    trace_mul_adIter_of_commute
      ((commute_neg_inv_pow_self hρ (k + 1)).mul_left (Commute.refl ρ)) X hkpos
  rw [sigmaRepairedTerm_apply, sigmaPrintedTerm_apply]
  rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
  · have hk₂ : 1 ≤ k₂ := by by_contra hlt; exact hk (Prod.ext rfl (by omega))
    rw [adIter_zero, adIter_zero, hsub k₂ hk₂, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, zero_add, htr_left hk₂ S, smul_zero,
      sub_zero]
  · rw [hsub k₁ hk₁]
    rcases Nat.eq_zero_or_pos k₂ with rfl | hk₂
    · rw [adIter_zero, adIter_zero, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul,
        Matrix.trace_smul, add_zero, htr_right hk₁ S, smul_zero, sub_zero]
    · rw [hsub k₂ hk₂]

/-- **Erratum #2 Exact $(0, 0)$ Correction Identity**: for a faithful density matrix `ρ`,
`sigmaRepairedTerm η L ρ 0 0 = sigmaPrintedTerm η L ρ 0 0 + (1 / 2) * η * (homodyneSignal L ρ) ^ 2`.
-/
theorem sigmaRepairedTerm_zero_zero {s : Type*} [Fintype s] [DecidableEq s]
    (η : ℝ) (L : Matrix s s ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.PosDef) (hρ_dm : ρ.IsDensityMatrix) :
    sigmaRepairedTerm η L ρ 0 0 =
      sigmaPrintedTerm η L ρ 0 0 + (1 / 2 : ℝ) * η * (homodyneSignal L ρ) ^ 2 := by
  let S : Matrix s s ℂ := L * ρ + ρ * Lᴴ
  let c : ℂ := homodyneSignal L ρ
  have hdet : IsUnit ρ.det := (Matrix.isUnit_iff_isUnit_det ρ).mp hρ.isUnit
  have hS_tr : S.trace = c := by
    have hcyc : S.trace = (ρ * (L + Lᴴ)).trace := by
      simp only [S, Matrix.mul_add, Matrix.trace_add, Matrix.trace_mul_comm L ρ]
    exact hcyc.trans (trace_mul_add_conjTranspose_eq_homodyneSignal hρ.isHermitian L)
  have h1 : (ρ⁻¹ * (S * ρ)).trace = c := by
    rw [Matrix.trace_mul_comm ρ⁻¹ (S * ρ), Matrix.mul_assoc, Matrix.mul_nonsing_inv ρ hdet,
      Matrix.mul_one, hS_tr]
  have h2 : (ρ⁻¹ * (ρ * S)).trace = c := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul ρ hdet, Matrix.one_mul, hS_tr]
  have h3 : (ρ⁻¹ * (ρ * ρ)).trace = 1 := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul ρ hdet, Matrix.one_mul, hρ_dm.trace]
  have hexp : (-ρ⁻¹ * (S - c • ρ) * (S - c • ρ)).trace =
      (-ρ⁻¹ * S * S).trace + ((homodyneSignal L ρ) ^ 2 : ℝ) := by
    have hm : -ρ⁻¹ * (S - c • ρ) * (S - c • ρ) =
        -ρ⁻¹ * S * S + c • (ρ⁻¹ * (S * ρ)) + c • (ρ⁻¹ * (ρ * S)) -
          (c * c) • (ρ⁻¹ * (ρ * ρ)) := by
      ext i j
      simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]
      ring
    rw [hm, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, h1, h2, h3]
    simp only [c, smul_eq_mul, mul_one, Complex.ofReal_pow]; ring
  rw [sigmaRepairedTerm_apply, sigmaPrintedTerm_apply]
  simp only [Nat.choose_self, Nat.cast_one, zero_add, Nat.cast_ofNat, pow_one, adIter_zero]
  rw [hexp, map_add, RCLike.re_eq_complex_re, Complex.ofReal_re]
  ring

end SeriesTerms

/-! ### Section 2: Section 5 Four-Term Trace Decomposition and Monomial Summary -/

section Section5Decomposition

/-- **Section 5 Four-Term Trace Decomposition (`main.tex`, ll. 683–695)** for `sigmaPrintedTerm`.
-/
theorem sigmaPrintedTerm_trace_decomp {s : Type*} [Fintype s] [DecidableEq s]
    (η : ℝ) (L : Matrix s s ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.PosDef) (k₁ k₂ : ℕ) :
    sigmaPrintedTerm η L ρ k₁ k₂ =
      η * ((((k₁ + k₂).choose k₁ : ℝ) / (((k₁ + 1 : ℕ) : ℝ) * ((k₁ + k₂ + 2 : ℕ) : ℝ))) *
        ((-1 : ℝ) ^ (k₁ + k₂ + 1) * RCLike.re (
          (ρ ^ (-(k₁ : ℤ) - (k₂ : ℤ) - 1) * adIter k₁ ρ L * ρ ^ 2 * adIter k₂ ρ Lᴴ).trace +
          (ρ ^ (-(k₁ : ℤ) - (k₂ : ℤ)) *
            (adIter k₁ ρ L * ρ * adIter k₂ ρ L +
              adIter k₁ ρ Lᴴ * ρ * adIter k₂ ρ Lᴴ)).trace +
          (ρ ^ (-(k₁ : ℤ) - (k₂ : ℤ) + 1) * adIter k₁ ρ Lᴴ * adIter k₂ ρ L).trace))) := by
  rw [sigmaPrintedTerm_apply]
  have hneg : (-ρ⁻¹) ^ (k₁ + k₂ + 1) = (-1 : ℝ) ^ (k₁ + k₂ + 1) • (ρ⁻¹) ^ (k₁ + k₂ + 1) := by
    rw [← neg_one_smul ℝ ρ⁻¹, smul_pow]
  rw [hneg, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
    posDef_trace_inv_pow_mul_adIter_symm_eq hρ L k₁ k₂, RCLike.smul_re]

/-- Binomial expansion of the iterated commutator
$\mathrm{ad}_\rho^k(X) = \sum_{j=0}^k (-1)^{k - j}\binom{k}{j} \rho^j X \rho^{k - j}$. -/
theorem adIter_eq_sum_pow_mul_pow {R : Type*} [Ring R] (k : ℕ) (ρ X : R) :
    adIter k ρ X = ∑ j ∈ Finset.range (k + 1),
      ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) • (ρ ^ j * X * ρ ^ (k - j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [adIter_succ_apply, ih, adOp_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have hstep (j : ℕ) :
        ρ * (((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) • (ρ ^ j * X * ρ ^ (k - j))) -
          (((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) • (ρ ^ j * X * ρ ^ (k - j))) * ρ =
        ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) • (ρ ^ (j + 1) * X * ρ ^ (k - j)) +
        ((-1 : ℤ) ^ (k + 1 - j) * (k.choose j : ℤ)) • (ρ ^ j * X * ρ ^ (k - j + 1)) := by
      rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_succ',
        mul_assoc (ρ ^ j * X), ← pow_succ,
        show ((-1 : ℤ) ^ (k + 1 - j) * (k.choose j : ℤ)) • (ρ ^ j * X * ρ ^ (k - j + 1)) =
          - (((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) • (ρ ^ j * X * ρ ^ (k - j + 1))) by
          by_cases hjk : j ≤ k
          · rw [← neg_zsmul, show k + 1 - j = (k - j) + 1 by omega, pow_succ]; ring_nf
          · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hjk)],
        sub_eq_add_neg]
    rw [Finset.sum_congr rfl fun j _ ↦ hstep j, Finset.sum_add_distrib,
      Finset.sum_range_succ _ k, Finset.sum_range_succ' _ k,
      Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ' _ k]
    have hmid :
        (∑ j ∈ Finset.range k,
          ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ)) • (ρ ^ (j + 1) * X * ρ ^ (k - j))) +
        (∑ j ∈ Finset.range k,
          ((-1 : ℤ) ^ (k + 1 - (j + 1)) * (k.choose (j + 1) : ℤ)) •
            (ρ ^ (j + 1) * X * ρ ^ (k - (j + 1) + 1))) =
        ∑ j ∈ Finset.range k,
          ((-1 : ℤ) ^ (k + 1 - (j + 1)) * ((k + 1).choose (j + 1) : ℤ)) •
            (ρ ^ (j + 1) * X * ρ ^ (k + 1 - (j + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j + 1 ≤ k := Finset.mem_range.mp hj
      rw [show k - (j + 1) + 1 = k - j by omega, show k + 1 - (j + 1) = k - j by omega,
        ← add_zsmul, Nat.choose_succ_succ, Nat.cast_add]
      congr 1; ring
    simp only [Nat.sub_self, Nat.choose_self, Nat.cast_one, pow_zero, mul_one, one_smul,
      Nat.sub_zero, Nat.choose_zero_right, pow_zero, mul_one]
    rw [← hmid]; abel

/-- Each trace block `(ρ ^ a * adIter k₁ ρ A * ρ ^ b * adIter k₂ ρ B).trace` with
`a + b = -(k₁ : ℤ) - (k₂ : ℤ) + 1` decomposes as a finite linear combination of monomial
traces `(ρ ^ (-(n : ℤ) + 1) * A * ρ ^ n * B).trace`. -/
theorem trace_zpow_mul_adIter_mul_pow_mul_adIter_eq_sum {s : Type*} [Fintype s] [DecidableEq s]
    {ρ : Matrix s s ℂ} (hρ : ρ.PosDef) (A B : Matrix s s ℂ) (a : ℤ) (b k₁ k₂ : ℕ)
    (hab : a + (b : ℤ) = -(k₁ : ℤ) - (k₂ : ℤ) + 1) :
    (ρ ^ a * adIter k₁ ρ A * ρ ^ b * adIter k₂ ρ B).trace =
      ∑ j₁ ∈ Finset.range (k₁ + 1), ∑ j₂ ∈ Finset.range (k₂ + 1),
        ((-1 : ℂ) ^ (k₁ - j₁ + (k₂ - j₂)) * (k₁.choose j₁ : ℂ) * (k₂.choose j₂ : ℂ)) *
          (ρ ^ (-((k₁ - j₁ + b + j₂ : ℕ) : ℤ) + 1) * A *
            ρ ^ (k₁ - j₁ + b + j₂) * B).trace := by
  have hdet : IsUnit ρ.det := (Matrix.isUnit_iff_isUnit_det ρ).mp hρ.isUnit
  have hpow_z (m : ℕ) : (ρ ^ m : Matrix s s ℂ) = ρ ^ (m : ℤ) := (zpow_natCast ρ m).symm
  rw [adIter_eq_sum_pow_mul_pow k₁, adIter_eq_sum_pow_mul_pow k₂]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ hj₁ ↦ Finset.sum_congr rfl fun j₂ hj₂ ↦ ?_
  have hj₁' : j₁ ≤ k₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
  have hj₂' : j₂ ≤ k₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
  have hsm (c : ℤ) (M : Matrix s s ℂ) : c • M = (c : ℂ) • M := by ext i j; simp
  simp only [hsm, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul]
  have htr :
      (ρ ^ a * (ρ ^ j₁ * A * ρ ^ (k₁ - j₁)) * ρ ^ b * (ρ ^ j₂ * B * ρ ^ (k₂ - j₂))).trace =
      (ρ ^ (-((k₁ - j₁ + b + j₂ : ℕ) : ℤ) + 1) * A * ρ ^ (k₁ - j₁ + b + j₂) * B).trace := by
    have hcyc :
        (ρ ^ a * (ρ ^ j₁ * A * ρ ^ (k₁ - j₁)) * ρ ^ b * (ρ ^ j₂ * B * ρ ^ (k₂ - j₂))).trace =
        (ρ ^ (k₂ - j₂) * (ρ ^ a * (ρ ^ j₁ * A * ρ ^ (k₁ - j₁)) * ρ ^ b *
          (ρ ^ j₂ * B))).trace := by
      rw [← Matrix.mul_assoc _ (ρ ^ j₂ * B) (ρ ^ (k₂ - j₂))]
      exact Matrix.trace_mul_comm _ (ρ ^ (k₂ - j₂))
    have hassoc :
        ρ ^ (k₂ - j₂) * (ρ ^ a * (ρ ^ j₁ * A * ρ ^ (k₁ - j₁)) * ρ ^ b * (ρ ^ j₂ * B)) =
        (ρ ^ (k₂ - j₂) * ρ ^ a * ρ ^ j₁) * A * (ρ ^ (k₁ - j₁) * ρ ^ b * ρ ^ j₂) * B := by
      simp only [Matrix.mul_assoc]
    have hfront : ρ ^ (k₂ - j₂) * ρ ^ a * ρ ^ j₁ =
        ρ ^ (-((k₁ - j₁ + b + j₂ : ℕ) : ℤ) + 1) := by
      rw [hpow_z (k₂ - j₂), hpow_z j₁, ← Matrix.zpow_add hdet, ← Matrix.zpow_add hdet]
      congr 1; omega
    have hmid : ρ ^ (k₁ - j₁) * ρ ^ b * ρ ^ j₂ = ρ ^ (k₁ - j₁ + b + j₂) := by
      rw [← pow_add, ← pow_add]
    rw [hcyc, hassoc, hfront, hmid]
  rw [htr]
  simp only [smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, pow_add]
  ring

/-- Reverse expansion of monomial trace `(ρ ^ (-(n : ℤ) + 1) * L₁ * ρ ^ n * L₂).trace` via
`pow_mul_eq_sum_adIter_mul_pow` (`PaychaFormula.lean`). -/
theorem trace_zpow_mul_pow_mul_eq_sum_adIter {s : Type*} [Fintype s] [DecidableEq s]
    {ρ : Matrix s s ℂ} (hρ : ρ.PosDef) (L₁ L₂ : Matrix s s ℂ) (n : ℕ) :
    (ρ ^ (-(n : ℤ) + 1) * L₁ * ρ ^ n * L₂).trace =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) *
        (ρ ^ (-(j : ℤ) + 1) * L₁ * adIter j ρ L₂).trace := by
  have hdet : IsUnit ρ.det := (Matrix.isUnit_iff_isUnit_det ρ).mp hρ.isUnit
  rw [Matrix.mul_assoc (ρ ^ (-(n : ℤ) + 1) * L₁), pow_mul_eq_sum_adIter_mul_pow n ρ L₂,
    Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hns : (n.choose j) • (adIter j ρ L₂ * ρ ^ (n - j)) =
      ((n.choose j : ℂ)) • (adIter j ρ L₂ * ρ ^ (n - j)) := (Nat.cast_smul_eq_nsmul ℂ _ _).symm
  rw [hns, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  have hexp : ((n - j : ℕ) : ℤ) + (-(n : ℤ) + 1) = -(j : ℤ) + 1 := by zify [hjn]; ring
  rw [← Matrix.mul_assoc (ρ ^ (-(n : ℤ) + 1) * L₁) (adIter j ρ L₂) (ρ ^ (n - j)),
    Matrix.trace_mul_comm _ (ρ ^ (n - j)), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← zpow_natCast ρ (n - j), ← Matrix.zpow_add hdet, hexp]

/-- **Section 5 Monomial Summary (`main.tex`, l. 696)**: each `sigmaPrintedTerm η L ρ k₁ k₂`
is an explicit finite real linear combination of `RCLike.re (ρ ^ (-(n : ℤ) + 1) * L₁ * ρ ^ n *
L₂).trace` for `L₁, L₂ ∈ {L, Lᴴ}` and `n ≤ k₁ + k₂ + 2`. -/
theorem sigmaPrintedTerm_eq_sum_monomial_traces {s : Type*} [Fintype s] [DecidableEq s]
    (η : ℝ) (L : Matrix s s ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.PosDef) (k₁ k₂ : ℕ) :
    sigmaPrintedTerm η L ρ k₁ k₂ =
      η * ((((k₁ + k₂).choose k₁ : ℝ) / (((k₁ + 1 : ℕ) : ℝ) * ((k₁ + k₂ + 2 : ℕ) : ℝ))) *
        ((-1 : ℝ) ^ (k₁ + k₂ + 1) *
          ∑ j₁ ∈ Finset.range (k₁ + 1), ∑ j₂ ∈ Finset.range (k₂ + 1),
            (-1 : ℝ) ^ (k₁ - j₁ + (k₂ - j₂)) * (k₁.choose j₁ : ℝ) * (k₂.choose j₂ : ℝ) *
              (RCLike.re (ρ ^ (-((k₁ - j₁ + 2 + j₂ : ℕ) : ℤ) + 1) * L *
                  ρ ^ (k₁ - j₁ + 2 + j₂) * Lᴴ).trace +
                RCLike.re (ρ ^ (-((k₁ - j₁ + 1 + j₂ : ℕ) : ℤ) + 1) * L *
                  ρ ^ (k₁ - j₁ + 1 + j₂) * L).trace +
                RCLike.re (ρ ^ (-((k₁ - j₁ + 1 + j₂ : ℕ) : ℤ) + 1) * Lᴴ *
                  ρ ^ (k₁ - j₁ + 1 + j₂) * Lᴴ).trace +
                RCLike.re (ρ ^ (-((k₁ - j₁ + 0 + j₂ : ℕ) : ℤ) + 1) * Lᴴ *
                  ρ ^ (k₁ - j₁ + 0 + j₂) * L).trace))) := by
  rw [sigmaPrintedTerm_trace_decomp η L hρ k₁ k₂]
  have h1 := trace_zpow_mul_adIter_mul_pow_mul_adIter_eq_sum hρ L Lᴴ
    (-(k₁ : ℤ) - (k₂ : ℤ) - 1) 2 k₁ k₂ (by omega)
  have h2 := trace_zpow_mul_adIter_mul_pow_mul_adIter_eq_sum hρ L L
    (-(k₁ : ℤ) - (k₂ : ℤ)) 1 k₁ k₂ (by omega)
  have h3 := trace_zpow_mul_adIter_mul_pow_mul_adIter_eq_sum hρ Lᴴ Lᴴ
    (-(k₁ : ℤ) - (k₂ : ℤ)) 1 k₁ k₂ (by omega)
  have h4 := trace_zpow_mul_adIter_mul_pow_mul_adIter_eq_sum hρ Lᴴ L
    (-(k₁ : ℤ) - (k₂ : ℤ) + 1) 0 k₁ k₂ (by omega)
  simp only [pow_zero, Matrix.mul_one] at h4
  have h2' :
      (ρ ^ (-(k₁ : ℤ) - (k₂ : ℤ)) * (adIter k₁ ρ L * ρ * adIter k₂ ρ L)).trace =
      (ρ ^ (-(k₁ : ℤ) - (k₂ : ℤ)) * adIter k₁ ρ L * ρ ^ 1 * adIter k₂ ρ L).trace := by
    simp only [pow_one, Matrix.mul_assoc]
  have h3' :
      (ρ ^ (-(k₁ : ℤ) - (k₂ : ℤ)) * (adIter k₁ ρ Lᴴ * ρ * adIter k₂ ρ Lᴴ)).trace =
      (ρ ^ (-(k₁ : ℤ) - (k₂ : ℤ)) * adIter k₁ ρ Lᴴ * ρ ^ 1 * adIter k₂ ρ Lᴴ).trace := by
    simp only [pow_one, Matrix.mul_assoc]
  have hsum4 (a b c d : ℕ → ℕ → ℝ) :
      ((∑ j₁ ∈ Finset.range (k₁ + 1), ∑ j₂ ∈ Finset.range (k₂ + 1), a j₁ j₂) +
       ((∑ j₁ ∈ Finset.range (k₁ + 1), ∑ j₂ ∈ Finset.range (k₂ + 1), b j₁ j₂) +
        (∑ j₁ ∈ Finset.range (k₁ + 1), ∑ j₂ ∈ Finset.range (k₂ + 1), c j₁ j₂))) +
       (∑ j₁ ∈ Finset.range (k₁ + 1), ∑ j₂ ∈ Finset.range (k₂ + 1), d j₁ j₂) =
      ∑ j₁ ∈ Finset.range (k₁ + 1), ∑ j₂ ∈ Finset.range (k₂ + 1),
        (a j₁ j₂ + b j₁ j₂ + c j₁ j₂ + d j₁ j₂) := by
    simp only [Finset.sum_add_distrib, add_assoc]
  rw [Matrix.mul_add, Matrix.trace_add, h2', h3', h1, h2, h3, h4]
  simp only [RCLike.re_eq_complex_re, Complex.add_re, Complex.re_sum]
  rw [hsum4]
  congr 3
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  set c : ℝ := (-1 : ℝ) ^ (k₁ - j₁ + (k₂ - j₂)) * (k₁.choose j₁ : ℝ) * (k₂.choose j₂ : ℝ)
  have hc : ((-1 : ℂ) ^ (k₁ - j₁ + (k₂ - j₂)) * (k₁.choose j₁ : ℂ) * (k₂.choose j₂ : ℂ)) =
      (c : ℂ) := by dsimp [c]; push_cast; rfl
  have hre (z : ℂ) : ((c : ℂ) * z).re = c * z.re := RCLike.re_ofReal_mul c z
  simp_rw [hc, hre]
  ring

end Section5Decomposition

/-! ### Section 3: Binomial Identities, Eigenbasis Reduction, and Scalar Series -/

section BinomialAndEigenbasis

/-- Alternating binomial identity
$\sum_{k=0}^d \binom{d}{k} \frac{(-1)^k}{k + 1} = \frac{1}{d + 1}$. -/
theorem sum_choose_neg_one_pow_div_add_one (d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) =
      1 / ((d : ℝ) + 1) := by
  have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
  refine mul_left_cancel₀ hd1 ?_
  rw [Finset.mul_sum, mul_one_div_cancel hd1]
  have hterm (k : ℕ) :
      ((d : ℝ) + 1) * ((d.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1)) =
      -(((d + 1).choose (k + 1) : ℝ) * (-1 : ℝ) ^ (k + 1)) := by
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hnat : ((d : ℝ) + 1) * (d.choose k : ℝ) =
        ((k : ℝ) + 1) * ((d + 1).choose (k + 1) : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq d k).trans (mul_comm _ _)
    rw [pow_succ']
    field_simp [hk1]
    exact hnat
  simp_rw [hterm, Finset.sum_neg_distrib]
  have hbin : ∑ j ∈ Finset.range (d + 2), ((d + 1).choose j : ℝ) * (-1 : ℝ) ^ j = 0 := by
    have h := add_pow (-1 : ℝ) 1 (d + 1)
    simp only [neg_add_cancel, one_pow, mul_one, zero_pow (Nat.succ_ne_zero d)] at h
    simpa [mul_comm] using h.symm
  rw [Finset.sum_range_succ' _ (d + 1), Nat.choose_zero_right, Nat.cast_one, pow_zero,
    mul_one] at hbin
  linarith

/-- Positive binomial identity
$\sum_{k=0}^d \binom{d}{k} \frac{1}{k + 1} = \frac{2^{d + 1} - 1}{d + 1}$. -/
theorem sum_choose_div_add_one (d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), (d.choose k : ℝ) / ((k : ℝ) + 1) =
      ((2 : ℝ) ^ (d + 1) - 1) / ((d : ℝ) + 1) := by
  have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
  refine mul_left_cancel₀ hd1 ?_
  rw [Finset.mul_sum, mul_div_cancel₀ _ hd1]
  have hterm (k : ℕ) :
      ((d : ℝ) + 1) * ((d.choose k : ℝ) / ((k : ℝ) + 1)) = ((d + 1).choose (k + 1) : ℝ) := by
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hnat : ((d : ℝ) + 1) * (d.choose k : ℝ) =
        ((k : ℝ) + 1) * ((d + 1).choose (k + 1) : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq d k).trans (mul_comm _ _)
    field_simp [hk1]; exact hnat
  simp_rw [hterm]
  have hsum : ∑ j ∈ Finset.range (d + 2), ((d + 1).choose j : ℝ) = (2 : ℝ) ^ (d + 1) := by
    exact_mod_cast Nat.sum_range_choose (d + 1)
  rw [Finset.sum_range_succ' _ (d + 1), Nat.choose_zero_right, Nat.cast_one] at hsum
  linarith

private lemma unitary_conj_adIter_apply {s : Type*} [Fintype s] [DecidableEq s]
    {ρ : Matrix s s ℂ} (hρ : ρ.IsHermitian) (X : Matrix s s ℂ) (k : ℕ) (i j : s) :
    ((↑hρ.eigenvectorUnitary : Matrix s s ℂ)ᴴ * adIter k ρ X *
        (↑hρ.eigenvectorUnitary : Matrix s s ℂ)) i j =
      ((hρ.eigenvalues i - hρ.eigenvalues j : ℝ) : ℂ) ^ k *
        ((↑hρ.eigenvectorUnitary : Matrix s s ℂ)ᴴ * X *
          (↑hρ.eigenvectorUnitary : Matrix s s ℂ)) i j := by
  set U : Matrix s s ℂ := ↑hρ.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hρ.eigenvectorUnitary
  have hspec : ρ = U * Matrix.diagonal (fun r ↦ (hρ.eigenvalues r : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hρ.spectral_theorem
  induction k with
  | zero => simp
  | succ k ih =>
    rw [adIter_succ_apply, adOp_def, Matrix.mul_sub, Matrix.sub_mul]
    have hL : Uᴴ * (ρ * adIter k ρ X) * U =
        Matrix.diagonal (fun r ↦ (hρ.eigenvalues r : ℂ)) * (Uᴴ * adIter k ρ X * U) := by
      nth_rw 1 [hspec]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul]
    have hR : Uᴴ * (adIter k ρ X * ρ) * U =
        (Uᴴ * adIter k ρ X * U) * Matrix.diagonal (fun r ↦ (hρ.eigenvalues r : ℂ)) := by
      nth_rw 2 [hspec]
      simp only [Matrix.mul_assoc, hU2, Matrix.mul_one]
    rw [hL, hR, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ih]
    push_cast; rw [pow_succ']; ring

private lemma unitary_conj_neg_inv_pow {s : Type*} [Fintype s] [DecidableEq s]
    {ρ : Matrix s s ℂ} (hρ : ρ.PosDef) (m : ℕ) :
    (-ρ⁻¹) ^ m = (↑hρ.isHermitian.eigenvectorUnitary : Matrix s s ℂ) *
        Matrix.diagonal (fun i ↦ (-(hρ.isHermitian.eigenvalues i : ℂ)⁻¹) ^ m) *
        (↑hρ.isHermitian.eigenvectorUnitary : Matrix s s ℂ)ᴴ := by
  set U : Matrix s s ℂ := ↑hρ.isHermitian.eigenvectorUnitary
  have hU1 : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hρ.isHermitian.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
  have hsp : ρ = U * Matrix.diagonal (fun i ↦ (hρ.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hρ.isHermitian.spectral_theorem
  have hinv_r :
      ρ * (U * Matrix.diagonal (fun i ↦ (hρ.isHermitian.eigenvalues i : ℂ)⁻¹) * Uᴴ) = 1 := by
    nth_rw 1 [hsp]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul, ← Matrix.mul_assoc _ _ Uᴴ,
      Matrix.diagonal_mul_diagonal]
    have h1 : Matrix.diagonal (fun i ↦ (hρ.isHermitian.eigenvalues i : ℂ) *
        (hρ.isHermitian.eigenvalues i : ℂ)⁻¹) = 1 := by
      rw [← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun i ↦
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hρ.eigenvalues_pos i).ne'))
    rw [h1, Matrix.one_mul, hU1]
  rw [Matrix.inv_eq_right_inv hinv_r, ← Matrix.neg_mul, ← Matrix.mul_neg, Matrix.diagonal_neg]
  induction m with
  | zero => simp [hU1]
  | succ m ih =>
    rw [pow_succ, ih]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU2, Matrix.one_mul, ← Matrix.mul_assoc _ _ Uᴴ,
      Matrix.diagonal_mul_diagonal]
    exact congrArg (fun M ↦ U * (M * Uᴴ))
      (congrArg Matrix.diagonal (funext fun i ↦ (pow_succ _ m).symm))

private lemma trace_neg_inv_pow_mul_adIter_eigenbasis {s : Type*} [Fintype s] [DecidableEq s]
    (L : Matrix s s ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.PosDef) (k₁ k₂ : ℕ) :
    ((-ρ⁻¹) ^ (k₁ + k₂ + 1) *
        adIter k₁ ρ (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ) *
        adIter k₂ ρ (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ)).trace =
      ((∑ i : s, ∑ j : s,
        (-1 : ℝ) ^ (k₁ + 1) / hρ.isHermitian.eigenvalues i ^ (k₁ + k₂ + 1) *
          (hρ.isHermitian.eigenvalues i - hρ.isHermitian.eigenvalues j) ^ (k₁ + k₂) *
          ‖((↑hρ.isHermitian.eigenvectorUnitary : Matrix s s ℂ)ᴴ *
            (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ) *
            (↑hρ.isHermitian.eigenvectorUnitary : Matrix s s ℂ)) i j‖ ^ 2 : ℝ) : ℂ) := by
  set U : Matrix s s ℂ := ↑hρ.isHermitian.eigenvectorUnitary
  set μ := hρ.isHermitian.eigenvalues
  set D := L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ
  set B := Uᴴ * D * U
  have hU1 : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hρ.isHermitian.eigenvectorUnitary
  have hD_herm : Dᴴ = D := (isHermitian_repairedDiffusion L hρ.isHermitian).eq
  have hB_herm : B.IsHermitian := by
    simp only [B, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, hD_herm]
  have htr : ((-ρ⁻¹) ^ (k₁ + k₂ + 1) * adIter k₁ ρ D * adIter k₂ ρ D).trace =
      (Matrix.diagonal (fun i ↦ (-(μ i : ℂ)⁻¹) ^ (k₁ + k₂ + 1)) *
        (Uᴴ * adIter k₁ ρ D * U) * (Uᴴ * adIter k₂ ρ D * U)).trace := by
    rw [unitary_conj_neg_inv_pow hρ (k₁ + k₂ + 1)]
    calc (U * Matrix.diagonal (fun i ↦ (-(μ i : ℂ)⁻¹) ^ (k₁ + k₂ + 1)) * Uᴴ *
            adIter k₁ ρ D * adIter k₂ ρ D).trace
        = (U * (Matrix.diagonal (fun i ↦ (-(μ i : ℂ)⁻¹) ^ (k₁ + k₂ + 1)) * Uᴴ *
            adIter k₁ ρ D * adIter k₂ ρ D)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Matrix.diagonal (fun i ↦ (-(μ i : ℂ)⁻¹) ^ (k₁ + k₂ + 1)) * Uᴴ *
            adIter k₁ ρ D * adIter k₂ ρ D) * U).trace := Matrix.trace_mul_comm U _
      _ = (Matrix.diagonal (fun i ↦ (-(μ i : ℂ)⁻¹) ^ (k₁ + k₂ + 1)) *
            (Uᴴ * adIter k₁ ρ D * ((U * Uᴴ) * adIter k₂ ρ D * U))).trace := by
            rw [hU1, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hdiag_tr (d : s → ℂ) (P Q : Matrix s s ℂ) :
      (Matrix.diagonal d * P * Q).trace = ∑ i : s, ∑ j : s, d i * (P i j * Q j i) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, mul_assoc]
  rw [htr, hdiag_tr]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [unitary_conj_adIter_apply hρ.isHermitian D k₁ i j,
    unitary_conj_adIter_apply hρ.isHermitian D k₂ j i]
  change (-(μ i : ℂ)⁻¹) ^ (k₁ + k₂ + 1) *
      (((μ i - μ j : ℝ) : ℂ) ^ k₁ * B i j * (((μ j - μ i : ℝ) : ℂ) ^ k₂ * B j i)) = _
  rw [(hB_herm.apply j i).symm]
  have hnorm : B i j * star (B i j) = (‖B i j‖ : ℂ) ^ 2 := by
    rw [RCLike.star_def, RCLike.mul_conj]; rfl
  have hdiff : ((μ j - μ i : ℝ) : ℂ) ^ k₂ = (-1 : ℂ) ^ k₂ * ((μ i - μ j : ℝ) : ℂ) ^ k₂ := by
    rw [Complex.ofReal_sub, Complex.ofReal_sub,
      show (μ j : ℂ) - (μ i : ℂ) = (-1 : ℂ) * ((μ i : ℂ) - (μ j : ℂ)) by ring, mul_pow]
  have hsign : (-1 : ℂ) ^ (k₁ + k₂ + 1) * (-1 : ℂ) ^ k₂ = (-1 : ℂ) ^ (k₁ + 1) := by
    rw [← pow_add, show k₁ + k₂ + 1 + k₂ = (k₁ + 1) + 2 * k₂ by omega, pow_add, pow_mul,
      neg_one_sq, one_pow, mul_one]
  have hfac : (-(μ i : ℂ)⁻¹) ^ (k₁ + k₂ + 1) =
      (-1 : ℂ) ^ (k₁ + k₂ + 1) * ((μ i : ℂ) ^ (k₁ + k₂ + 1))⁻¹ := by
    rw [neg_eq_neg_one_mul, mul_pow, inv_pow]
  calc (-(μ i : ℂ)⁻¹) ^ (k₁ + k₂ + 1) *
        (((μ i - μ j : ℝ) : ℂ) ^ k₁ * B i j *
        (((μ j - μ i : ℝ) : ℂ) ^ k₂ * star (B i j)))
      = ((-1 : ℂ) ^ (k₁ + k₂ + 1) * (-1 : ℂ) ^ k₂) * ((μ i : ℂ) ^ (k₁ + k₂ + 1))⁻¹ *
          (((μ i - μ j : ℝ) : ℂ) ^ k₁ * ((μ i - μ j : ℝ) : ℂ) ^ k₂) *
          (B i j * star (B i j)) := by
          rw [hfac, hdiff]; ring
    _ = (-1 : ℂ) ^ (k₁ + 1) / (μ i : ℂ) ^ (k₁ + k₂ + 1) *
          ((μ i : ℂ) - (μ j : ℂ)) ^ (k₁ + k₂) * (‖B i j‖ : ℂ) ^ 2 := by
          rw [hsign, ← pow_add, Complex.ofReal_sub, hnorm, div_eq_mul_inv]

/-- **Eigenbasis Reduction (`sigmaRepairedTerm`)**: expresses `sigmaRepairedTerm η L ρ k₁ k₂`
in the eigenbasis of `ρ`. -/
theorem sigmaRepairedTerm_eq_sum_eigenbasis {s : Type*} [Fintype s] [DecidableEq s]
    (η : ℝ) (L : Matrix s s ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.PosDef) (k₁ k₂ : ℕ) :
    sigmaRepairedTerm η L ρ k₁ k₂ =
      η * ∑ i : s, ∑ j : s,
        ((k₁ + k₂).choose k₁ : ℝ) / (((k₁ + 1 : ℕ) : ℝ) * ((k₁ + k₂ + 2 : ℕ) : ℝ)) *
          (-1 : ℝ) ^ (k₁ + 1) / hρ.isHermitian.eigenvalues i ^ (k₁ + k₂ + 1) *
          (hρ.isHermitian.eigenvalues i - hρ.isHermitian.eigenvalues j) ^ (k₁ + k₂) *
          ‖((↑hρ.isHermitian.eigenvectorUnitary : Matrix s s ℂ)ᴴ *
            (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ) *
            (↑hρ.isHermitian.eigenvectorUnitary : Matrix s s ℂ)) i j‖ ^ 2 := by
  rw [sigmaRepairedTerm_apply, trace_neg_inv_pow_mul_adIter_eigenbasis L hρ k₁ k₂,
    RCLike.re_eq_complex_re, Complex.ofReal_re, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Complex trace form of `sigmaRepairedTerm_eq_paychaRightTerm`. -/
theorem paychaRightTerm_trace_eq_sigmaRepairedTerm {s : Type*} [Fintype s] [DecidableEq s]
    {η : ℝ} (hη : 0 ≤ η) (L : Matrix s s ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.PosDef) (k₁ k₂ : ℕ) :
    (paychaRightTerm (negMulLogTaylorCoeff (spectralCenter ρ)) (spectralCenter ρ) 2 ![k₁, k₂] ρ
      ((Real.sqrt η : ℂ) • (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ))).trace =
      (sigmaRepairedTerm η L ρ k₁ k₂ : ℂ) := by
  refine Complex.ext ?_ ?_
  · rw [Complex.ofReal_re, ← RCLike.re_eq_complex_re,
      sigmaRepairedTerm_eq_paychaRightTerm hη L hρ k₁ k₂]
  · rw [paychaRightTerm_negMulLog_trace hη L hρ k₁ k₂,
      trace_neg_inv_pow_mul_adIter_eigenbasis L hρ k₁ k₂, ← Complex.ofReal_mul]
    exact (Complex.ofReal_im _).symm

/-- **Antidiagonal Degree-`d` Sum Identity**: collapses the degree-`d` antidiagonal sum
$\sum_{k=0}^d \Sigma_{\mathrm{rep}}(k, d - k)$ via `sum_choose_neg_one_pow_div_add_one`. -/
theorem sum_sigmaRepairedTerm_antidiagonal {s : Type*} [Fintype s] [DecidableEq s]
    (η : ℝ) (L : Matrix s s ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.PosDef) (d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), sigmaRepairedTerm η L ρ k (d - k) =
      -η * ∑ i : s, ∑ j : s,
        (1 / (((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ))) *
          (1 / hρ.isHermitian.eigenvalues i) *
          ((hρ.isHermitian.eigenvalues i - hρ.isHermitian.eigenvalues j) /
            hρ.isHermitian.eigenvalues i) ^ d *
          ‖((↑hρ.isHermitian.eigenvectorUnitary : Matrix s s ℂ)ᴴ *
            (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ) *
            (↑hρ.isHermitian.eigenvectorUnitary : Matrix s s ℂ)) i j‖ ^ 2 := by
  set U : Matrix s s ℂ := ↑hρ.isHermitian.eigenvectorUnitary
  set μ := hρ.isHermitian.eigenvalues
  set D := L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ
  set B := Uᴴ * D * U
  have hterm (k : ℕ) (hk : k ∈ Finset.range (d + 1)) :
      sigmaRepairedTerm η L ρ k (d - k) =
        ∑ i : s, ∑ j : s,
          ((d.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1)) *
            (-η * (1 / ((d + 2 : ℕ) : ℝ)) * (1 / μ i) * ((μ i - μ j) / μ i) ^ d *
              ‖B i j‖ ^ 2) := by
    have hkd : k + (d - k) = d := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [sigmaRepairedTerm_eq_sum_eigenbasis η L hρ k (d - k), hkd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hμi : μ i ≠ 0 := (hρ.eigenvalues_pos i).ne'
    rw [div_pow, pow_succ' (μ i) d, pow_succ' (-1 : ℝ) k,
      show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
    field_simp [hμi]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.range (d + 1)), ← Finset.sum_mul,
    sum_choose_neg_one_pow_div_add_one d]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (d : ℝ) + 1 = ((d + 1 : ℕ) : ℝ) by push_cast; ring]; ring

private lemma hasSum_neg_pow_div_mul_add_one_add_two_neg_one :
    HasSum (fun d : ℕ ↦ -(-1 : ℝ) ^ d / (((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ)))
      (1 - 2 * Real.log 2) := by
  let f : ℕ → ℝ := fun d ↦ (-1 : ℝ) ^ d / (((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ))
  have hs : Summable f := by
    have h2 : Summable fun d : ℕ ↦ 1 / ((d + 1 : ℕ) : ℝ) ^ 2 :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine Summable.of_norm_bounded h2 fun d ↦ ?_
    have h1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have h2' : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hle : ((d + 1 : ℕ) : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (d + 1)
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (mul_pos h1 h2')]
    refine div_le_div_of_nonneg_left zero_le_one (pow_pos h1 2) ?_
    rw [sq]; exact mul_le_mul_of_nonneg_left hle h1.le
  have hint_term (d : ℕ) : f d = ∫ t in (0 : ℝ)..1, (-t) ^ d * (1 - t) := by
    have hfun : (fun t : ℝ ↦ (-t) ^ d * (1 - t)) =
        fun t ↦ (-1 : ℝ) ^ d * t ^ d - (-1 : ℝ) ^ d * t ^ (d + 1) := by
      ext t; rw [neg_eq_neg_one_mul, mul_pow, pow_succ]; ring
    rw [hfun, intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun t : ℝ ↦ (-1 : ℝ) ^ d * t ^ d).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun t : ℝ ↦ (-1 : ℝ) ^ d * t ^ (d + 1)).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
    have hd2 : ((d : ℝ) + 2) ≠ 0 := by positivity
    dsimp [f]
    rw [show ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 by push_cast; ring,
      show ((d + 2 : ℕ) : ℝ) = (d : ℝ) + 2 by push_cast; ring]
    field_simp [hd1, hd2]; ring
  have hint_main : ∫ t in (0 : ℝ)..1, (1 - t) / (1 + t) = 2 * Real.log 2 - 1 := by
    have heq : Set.EqOn (fun t : ℝ ↦ (1 - t) / (1 + t)) (fun t : ℝ ↦ 2 * (t + 1)⁻¹ - 1)
        (Set.uIcc 0 1) := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hpos1 : t + 1 ≠ 0 := by linarith [ht.1]
      have hpos2 : 1 + t ≠ 0 := by linarith [ht.1]
      field_simp [hpos1, hpos2]; ring
    have hc : IntervalIntegrable (fun t : ℝ ↦ (t + 1)⁻¹) MeasureTheory.volume 0 1 :=
      ContinuousOn.intervalIntegrable_of_Icc zero_le_one
        (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ne_of_gt (by linarith [ht.1]))
    have hlog : ∫ t in (0 : ℝ)..1, (t + 1)⁻¹ = Real.log 2 := by
      rw [intervalIntegral.integral_comp_add_right (fun x : ℝ ↦ x⁻¹) 1,
        integral_inv_of_pos (by norm_num) (by norm_num)]
      norm_num
    rw [intervalIntegral.integral_congr heq,
      intervalIntegral.integral_sub (hc.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, hlog, intervalIntegral.integral_const]
    norm_num
  have hc_rem (N : ℕ) : IntervalIntegrable (fun t : ℝ ↦ (-t) ^ N * ((1 - t) / (1 + t)))
      MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one <|
      ((continuous_neg.comp continuous_id).pow N).continuousOn.mul
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ by linarith [ht.1])
  have hpart (N : ℕ) :
      ∑ d ∈ Finset.range N, f d =
        (2 * Real.log 2 - 1) - ∫ t in (0 : ℝ)..1, (-t) ^ N * ((1 - t) / (1 + t)) := by
    have hsum_int : ∑ d ∈ Finset.range N, f d =
        ∫ t in (0 : ℝ)..1, ∑ d ∈ Finset.range N, (-t) ^ d * (1 - t) := by
      rw [Finset.sum_congr rfl fun d _ ↦ hint_term d,
        ← intervalIntegral.integral_finsetSum fun d _ ↦
          (by fun_prop : Continuous fun t : ℝ ↦ (-t) ^ d * (1 - t)).intervalIntegrable 0 1]
    have heq : Set.EqOn (fun t : ℝ ↦ ∑ d ∈ Finset.range N, (-t) ^ d * (1 - t))
        (fun t : ℝ ↦ (1 - t) / (1 + t) - (-t) ^ N * ((1 - t) / (1 + t))) (Set.uIcc 0 1) := by
      intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
      have hpos : 1 + t ≠ 0 := by linarith [ht.1]
      dsimp only; rw [← Finset.sum_mul]
      have hg := geom_sum_mul_neg (-t) N; rw [sub_neg_eq_add] at hg
      rw [eq_div_of_mul_eq hpos hg]; field_simp [hpos]
    have hc1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) / (1 + t)) MeasureTheory.volume 0 1 :=
      ContinuousOn.intervalIntegrable_of_Icc zero_le_one
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ by linarith [ht.1])
    rw [hsum_int, intervalIntegral.integral_congr heq, intervalIntegral.integral_sub hc1 (hc_rem N),
      hint_main]
  have hrem_bound (N : ℕ) :
      |∫ t in (0 : ℝ)..1, (-t) ^ N * ((1 - t) / (1 + t))| ≤ 1 / ((N : ℝ) + 1) := by
    have hpow : IntervalIntegrable (fun t : ℝ ↦ t ^ N) MeasureTheory.volume 0 1 :=
      (continuous_pow N).intervalIntegrable 0 1
    have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        -(t ^ N) ≤ (-t) ^ N * ((1 - t) / (1 + t)) ∧
          (-t) ^ N * ((1 - t) / (1 + t)) ≤ t ^ N := by
      intro t ⟨ht0, ht1⟩
      have hfac_nn : 0 ≤ (1 - t) / (1 + t) := div_nonneg (by linarith) (by linarith)
      have hfac_le : (1 - t) / (1 + t) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      refine abs_le.mp ?_
      rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg ht0, abs_of_nonneg hfac_nn]
      exact mul_le_of_le_one_right (pow_nonneg ht0 N) hfac_le
    have hint_pow : ∫ t in (0 : ℝ)..1, t ^ N = 1 / ((N : ℝ) + 1) := by rw [integral_pow]; simp
    exact abs_le.mpr ⟨by
      calc -(1 / ((N : ℝ) + 1)) = -(∫ t in (0 : ℝ)..1, t ^ N) := by rw [hint_pow]
        _ = ∫ t in (0 : ℝ)..1, -(t ^ N) := intervalIntegral.integral_neg.symm
        _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one hpow.neg (hc_rem N)
            fun t ht ↦ (hle t ht).1,
      (intervalIntegral.integral_mono_on zero_le_one (hc_rem N) hpow
        fun t ht ↦ (hle t ht).2).trans_eq hint_pow⟩
  have hrem_tend :
      Filter.Tendsto (fun N : ℕ ↦ ∫ t in (0 : ℝ)..1, (-t) ^ N * ((1 - t) / (1 + t)))
        Filter.atTop (𝓝 0) :=
    squeeze_zero_norm (fun N ↦ by simpa [Real.norm_eq_abs] using hrem_bound N)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have htend_part :
      Filter.Tendsto (fun N : ℕ ↦ ∑ d ∈ Finset.range N, f d) Filter.atTop
        (𝓝 (2 * Real.log 2 - 1)) := by
    simp_rw [hpart]; simpa using tendsto_const_nhds.sub hrem_tend
  have hsum_f : HasSum f (2 * Real.log 2 - 1) :=
    tendsto_nhds_unique htend_part hs.hasSum.tendsto_sum_nat ▸ hs.hasSum
  simpa [f, neg_div] using hsum_f.neg

/-- Exact scalar series evaluation on `[-1, 1)`:
$\sum_{d=0}^\infty \frac{-x^d}{(d+1)(d+2)} = -\frac{(1 - x)\ln(1 - x) + x}{x^2}$
(with value `-1 / 2` at `x = 0`). -/
theorem hasSum_neg_pow_div_mul_add_one_add_two {x : ℝ} (hx_ge : -1 ≤ x) (hx_lt : x < 1) :
    HasSum (fun d : ℕ ↦ -x ^ d / (((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ)))
      (if x = 0 then -(1 / 2 : ℝ) else -(((1 - x) * Real.log (1 - x) + x) / x ^ 2)) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp only [↓reduceIte]
    have hsingle := hasSum_single (0 : ℕ) (f := fun d : ℕ ↦
      -(0 : ℝ) ^ d / (((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ))) fun d hd ↦ by
      rw [zero_pow hd]; norm_num
    rwa [show -(0 : ℝ) ^ 0 / (((0 + 1 : ℕ) : ℝ) * ((0 + 2 : ℕ) : ℝ)) = -(1 / 2 : ℝ) by
      norm_num] at hsingle
  · simp only [hx0, ↓reduceIte]
    rcases hx_ge.eq_or_lt with rfl | hx_gt
    · convert hasSum_neg_pow_div_mul_add_one_add_two_neg_one using 2; ring
    · have habs : |x| < 1 := abs_lt.mpr ⟨hx_gt, hx_lt⟩
      have hg := Real.hasSum_pow_div_log_of_abs_lt_one habs
      have hg_shift : HasSum (fun d : ℕ ↦ x ^ (d + 2) / ((d + 2 : ℕ) : ℝ))
          (-Real.log (1 - x) - x) := by
        have hs := (hasSum_nat_add_iff' 1).mpr hg
        simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at hs
        refine hs.congr_fun fun d ↦ ?_; congr 1; push_cast; ring
      have hg_mul : HasSum (fun d : ℕ ↦ x ^ (d + 2) / ((d + 1 : ℕ) : ℝ))
          (-x * Real.log (1 - x)) := by
        simpa [pow_succ', mul_div_assoc, mul_neg] using hg.mul_left x
      have hdiff : HasSum (fun d : ℕ ↦ x ^ (d + 2) / (((d + 2 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ)))
          ((1 - x) * Real.log (1 - x) + x) := by
        rw [show (1 - x) * Real.log (1 - x) + x =
            (-x * Real.log (1 - x)) - (-Real.log (1 - x) - x) by ring]
        refine (hg_mul.sub hg_shift).congr_fun fun d ↦ ?_
        have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        have hd2 : ((d + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        field_simp [hd1, hd2]; push_cast; ring
      have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
      rw [show -(((1 - x) * Real.log (1 - x) + x) / x ^ 2) =
          -(x ^ 2)⁻¹ * ((1 - x) * Real.log (1 - x) + x) by ring]
      refine (hdiff.mul_left (-(x ^ 2)⁻¹)).congr_fun fun d ↦ ?_
      have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hd2 : ((d + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      rw [pow_add]; field_simp [hd1, hd2, hx2]

end BinomialAndEigenbasis

/-! ### Section 4: Tight Antidiagonal and Unconditional Convergence Theorems -/

section ConvergenceTheorems

private lemma isHermitian_eigenvalues_congr {s : Type*} [Fintype s] [DecidableEq s]
    {X Y : Matrix s s ℂ} (hXY : X = Y) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    hX.eigenvalues = hY.eigenvalues := by
  subst hXY; rfl

private lemma isHermitian_eigenvectorUnitary_congr {s : Type*} [Fintype s] [DecidableEq s]
    {X Y : Matrix s s ℂ} (hXY : X = Y) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (hX.eigenvectorUnitary : Matrix s s ℂ) = hY.eigenvectorUnitary := by
  subst hXY; rfl

private lemma maxEigenvalue_congr {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℂ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

private lemma symm_sum_dslope_negMulLog_eq {s : Type*} [Fintype s]
    {μ : s → ℝ} (hμ : ∀ i : s, 0 < μ i) {B : Matrix s s ℂ} (hB : B.IsHermitian) :
    (∑ i : s, ∑ j : s, (1 / μ i) *
      (if (μ i - μ j) / μ i = 0 then -(1 / 2 : ℝ)
        else -(((1 - (μ i - μ j) / μ i) * Real.log (1 - (μ i - μ j) / μ i) +
          (μ i - μ j) / μ i) / ((μ i - μ j) / μ i) ^ 2)) * ‖B i j‖ ^ 2) =
    ∑ i : s, ∑ j : s, (1 / 2 : ℝ) * dslope (deriv Real.negMulLog) (μ i) (μ j) * ‖B i j‖ ^ 2 := by
  let S_val : s → s → ℝ := fun i j ↦ (1 / μ i) *
    (if (μ i - μ j) / μ i = 0 then -(1 / 2 : ℝ)
      else -(((1 - (μ i - μ j) / μ i) * Real.log (1 - (μ i - μ j) / μ i) +
        (μ i - μ j) / μ i) / ((μ i - μ j) / μ i) ^ 2))
  have hBnorm (i j : s) : ‖B j i‖ ^ 2 = ‖B i j‖ ^ 2 := by
    rw [(hB.apply j i).symm, norm_star]
  have hsymm :
      (∑ i : s, ∑ j : s, S_val i j * ‖B i j‖ ^ 2) =
      ∑ i : s, ∑ j : s, ((S_val i j + S_val j i) / 2) * ‖B i j‖ ^ 2 := by
    have hswap : (∑ i : s, ∑ j : s, S_val j i * ‖B i j‖ ^ 2) =
        ∑ i : s, ∑ j : s, S_val i j * ‖B i j‖ ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hBnorm i j]
    have hadd : (∑ i : s, ∑ j : s, ((S_val i j + S_val j i) / 2) * ‖B i j‖ ^ 2) =
        ((∑ i : s, ∑ j : s, S_val i j * ‖B i j‖ ^ 2) +
         (∑ i : s, ∑ j : s, S_val j i * ‖B i j‖ ^ 2)) / 2 := by
      rw [add_div, Finset.sum_div, Finset.sum_div]
      simp_rw [Finset.sum_div]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hadd, hswap, add_self_div_two]
  change (∑ i : s, ∑ j : s, S_val i j * ‖B i j‖ ^ 2) = _
  rw [hsymm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rcases eq_or_ne (μ i) (μ j) with hij | hij
  · have hdiag : dslope (deriv Real.negMulLog) (μ i) (μ j) = -(μ i)⁻¹ := by
      rw [← hij, dslope_same]
      have hev : deriv Real.negMulLog =ᶠ[𝓝 (μ i)] fun x ↦ -(1 + Real.log x) := by
        filter_upwards [isOpen_Ioi.mem_nhds (hμ i)] with x hx
        exact (Real.deriv_negMulLog hx.ne').trans (by ring)
      have hd : deriv (fun x : ℝ ↦ -(1 + Real.log x)) (μ i) = -(μ i)⁻¹ := by
        simp [Real.deriv_log]
      rw [hev.deriv_eq, hd]
    rw [hdiag]; dsimp [S_val]; simp [hij]; ring
  · have hμi : μ i ≠ 0 := (hμ i).ne'
    have hμj : μ j ≠ 0 := (hμ j).ne'
    have hsub1 : μ i - μ j ≠ 0 := sub_ne_zero.mpr hij
    have hsub2 : μ j - μ i ≠ 0 := sub_ne_zero.mpr hij.symm
    have hS1 : S_val i j =
        -(μ j * (Real.log (μ j) - Real.log (μ i)) + (μ i - μ j)) / (μ i - μ j) ^ 2 := by
      dsimp [S_val]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (div_ne_zero hsub1 hμi),
        show 1 - (μ i - μ j) / μ i = μ j / μ i by field_simp [hμi]; ring, Real.log_div hμj hμi]
      field_simp [hμi, hsub1]
    have hS2 : S_val j i =
        -(μ i * (Real.log (μ i) - Real.log (μ j)) + (μ j - μ i)) / (μ i - μ j) ^ 2 := by
      dsimp [S_val]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (div_ne_zero hsub2 hμj),
        show 1 - (μ j - μ i) / μ j = μ i / μ j by field_simp [hμj]; ring, Real.log_div hμi hμj]
      field_simp [hμj, hsub2]; ring
    have hds : dslope (deriv Real.negMulLog) (μ i) (μ j) =
        -(Real.log (μ j) - Real.log (μ i)) / (μ j - μ i) := by
      rw [dslope_of_ne _ hij.symm, slope_def_field, Real.deriv_negMulLog hμj,
        Real.deriv_negMulLog hμi]
      ring
    rw [hS1, hS2, hds]; field_simp [hsub1, hsub2]; ring

/-- **Sharp Antidiagonal Convergence Theorem (Erratum #3)**: whenever `[Nonempty s]`,
`0 ≤ η`, `ρ.PosDef`, and $\lambda_{\max}(\rho) \le 2\lambda_{\min}(\rho)$, the antidiagonal
partial sums $\sum_{k=0}^d \Sigma_{\mathrm{rep}}(k, d - k)$ converge to the exact
Fréchet-Hessian entropy production rate. -/
theorem hasSum_antidiagonal_sigmaRepairedTerm {s : Type*} [Fintype s] [DecidableEq s]
    [Nonempty s] {η : ℝ} (hη : 0 ≤ η) (L : Matrix s s ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.PosDef)
    (hratio : hρ.isHermitian.maxEigenvalue ≤ 2 * hρ.isHermitian.minEigenvalue) :
    HasSum (fun d : ℕ ↦ ∑ k ∈ Finset.range (d + 1), sigmaRepairedTerm η L ρ k (d - k))
      ((1 / 2 : ℝ) * RCLike.re (Matrix.traceSpectralHessianCLM Real.negMulLog (hermProjCLM ρ)
        (hermProjCLM ((Real.sqrt η : ℂ) • (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ)))
        (hermProjCLM ((Real.sqrt η : ℂ) •
          (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ))))) := by
  set U : Matrix s s ℂ := ↑hρ.isHermitian.eigenvectorUnitary
  set μ := hρ.isHermitian.eigenvalues
  set D : Matrix s s ℂ := L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ
  set B : Matrix s s ℂ := Uᴴ * D * U
  have hD_herm : D.IsHermitian := isHermitian_repairedDiffusion L hρ.isHermitian
  have hG_herm : ((Real.sqrt η : ℂ) • D).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      hD_herm.eq]
  have hB_herm : B.IsHermitian := by
    simp only [B, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD_herm.eq, Matrix.mul_assoc]
  have hterm_eq (d : ℕ) :
      ∑ k ∈ Finset.range (d + 1), sigmaRepairedTerm η L ρ k (d - k) =
        ∑ p ∈ (Finset.univ : Finset (s × s)),
          (η * (1 / μ p.1) * ‖B p.1 p.2‖ ^ 2) *
            (-((μ p.1 - μ p.2) / μ p.1) ^ d / (((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ))) := by
    rw [sum_sigmaRepairedTerm_antidiagonal η L hρ d, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hp_hasSum (p : s × s) :
      HasSum (fun d : ℕ ↦ (η * (1 / μ p.1) * ‖B p.1 p.2‖ ^ 2) *
          (-((μ p.1 - μ p.2) / μ p.1) ^ d / (((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ))))
        ((η * (1 / μ p.1) * ‖B p.1 p.2‖ ^ 2) *
          (if (μ p.1 - μ p.2) / μ p.1 = 0 then -(1 / 2 : ℝ)
            else -(((1 - (μ p.1 - μ p.2) / μ p.1) *
              Real.log (1 - (μ p.1 - μ p.2) / μ p.1) +
              (μ p.1 - μ p.2) / μ p.1) / ((μ p.1 - μ p.2) / μ p.1) ^ 2))) := by
    have hμ1 : 0 < μ p.1 := hρ.eigenvalues_pos p.1
    have hμ2 : 0 < μ p.2 := hρ.eigenvalues_pos p.2
    have hmin1 := hρ.isHermitian.minEigenvalue_le_eigenvalues p.1
    have hmax2 := hρ.isHermitian.eigenvalues_le_maxEigenvalue p.2
    exact (hasSum_neg_pow_div_mul_add_one_add_two
      (by rw [le_div_iff₀ hμ1]; linarith) (by rw [div_lt_one hμ1]; linarith)).mul_left _
  have hsum_all := hasSum_sum (s := Finset.univ) fun p _ ↦ hp_hasSum p
  have hsum_target :
      (∑ p ∈ (Finset.univ : Finset (s × s)),
        (η * (1 / μ p.1) * ‖B p.1 p.2‖ ^ 2) *
          (if (μ p.1 - μ p.2) / μ p.1 = 0 then -(1 / 2 : ℝ)
            else -(((1 - (μ p.1 - μ p.2) / μ p.1) *
              Real.log (1 - (μ p.1 - μ p.2) / μ p.1) +
              (μ p.1 - μ p.2) / μ p.1) / ((μ p.1 - μ p.2) / μ p.1) ^ 2))) =
      (1 / 2 : ℝ) * RCLike.re (Matrix.traceSpectralHessianCLM Real.negMulLog (hermProjCLM ρ)
        (hermProjCLM ((Real.sqrt η : ℂ) • D)) (hermProjCLM ((Real.sqrt η : ℂ) • D))) := by
    rw [Matrix.re_traceSpectralHessianCLM_self_eq_sum]
    set hA := Matrix.isHermitian_iff_isSelfAdjoint.mpr (hermProjCLM ρ).2
    have heq1 : (hermProjCLM ρ : Matrix s s ℂ) = ρ := hermProjCLM_of_isHermitian hρ.isHermitian
    have heq2 : (hermProjCLM ((Real.sqrt η : ℂ) • D) : Matrix s s ℂ) = (Real.sqrt η : ℂ) • D :=
      hermProjCLM_of_isHermitian hG_herm
    have hconj_eig (i j : s) :
        ‖((hA.eigenvectorUnitary : Matrix s s ℂ)ᴴ *
            (hermProjCLM ((Real.sqrt η : ℂ) • D) : Matrix s s ℂ) *
            (hA.eigenvectorUnitary : Matrix s s ℂ)) i j‖ ^ 2 = η * ‖B i j‖ ^ 2 := by
      rw [heq2, isHermitian_eigenvectorUnitary_congr heq1 hA hρ.isHermitian,
        Matrix.mul_smul, Matrix.smul_mul]
      change ‖((Real.sqrt η : ℂ) • B) i j‖ ^ 2 = η * ‖B i j‖ ^ 2
      rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg η), mul_pow, Real.sq_sqrt hη]
    dsimp only; simp_rw [hconj_eig, isHermitian_eigenvalues_congr heq1 hA hρ.isHermitian]
    rw [Fintype.sum_prod_type]
    have hfac1 :
        (∑ i : s, ∑ j : s, (η * (1 / μ i) * ‖B i j‖ ^ 2) *
          (if (μ i - μ j) / μ i = 0 then -(1 / 2 : ℝ)
            else -(((1 - (μ i - μ j) / μ i) * Real.log (1 - (μ i - μ j) / μ i) +
              (μ i - μ j) / μ i) / ((μ i - μ j) / μ i) ^ 2))) =
        η * ∑ i : s, ∑ j : s, (1 / μ i) *
          (if (μ i - μ j) / μ i = 0 then -(1 / 2 : ℝ)
            else -(((1 - (μ i - μ j) / μ i) * Real.log (1 - (μ i - μ j) / μ i) +
              (μ i - μ j) / μ i) / ((μ i - μ j) / μ i) ^ 2)) * ‖B i j‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hfac2 :
        (1 / 2 : ℝ) * ∑ i : s, ∑ j : s, dslope (deriv Real.negMulLog) (μ i) (μ j) *
          (η * ‖B i j‖ ^ 2) =
        η * ∑ i : s, ∑ j : s,
          (1 / 2 : ℝ) * dslope (deriv Real.negMulLog) (μ i) (μ j) * ‖B i j‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfac1, symm_sum_dslope_negMulLog_eq (fun i ↦ hρ.eigenvalues_pos i) hB_herm, hfac2]
  rw [hsum_target] at hsum_all
  exact hsum_all.congr_fun fun d ↦ hterm_eq d

/-- Antidiagonal summability and `tsum` equality under
$\lambda_{\max}(\rho) \le 2\lambda_{\min}(\rho)$. -/
theorem tsum_antidiagonal_sigmaRepairedTerm_eq {s : Type*} [Fintype s] [DecidableEq s]
    [Nonempty s] {η : ℝ} (hη : 0 ≤ η) (L : Matrix s s ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.PosDef)
    (hratio : hρ.isHermitian.maxEigenvalue ≤ 2 * hρ.isHermitian.minEigenvalue) :
    Summable (fun d : ℕ ↦ ∑ k ∈ Finset.range (d + 1), sigmaRepairedTerm η L ρ k (d - k)) ∧
      (∑' d : ℕ, ∑ k ∈ Finset.range (d + 1), sigmaRepairedTerm η L ρ k (d - k)) =
        (1 / 2 : ℝ) * RCLike.re (Matrix.traceSpectralHessianCLM Real.negMulLog (hermProjCLM ρ)
          (hermProjCLM ((Real.sqrt η : ℂ) • (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ)))
          (hermProjCLM ((Real.sqrt η : ℂ) •
            (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ)))) :=
  have hs := hasSum_antidiagonal_sigmaRepairedTerm hη L hρ hratio
  ⟨hs.summable, hs.tsum_eq⟩

private def sigmaAntidiagEquiv : (Σ d : ℕ, Fin (d + 1)) ≃ ℕ × ℕ where
  toFun q := (q.2.1, q.1 - q.2.1)
  invFun p := ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
  left_inv q := by
    rcases q with ⟨d, ⟨k, hk⟩⟩
    have hd : k + (d - k) = d := Nat.add_sub_of_le (Nat.lt_succ_iff.mp hk)
    exact Sigma.ext hd ((Fin.heq_ext_iff (congrArg (· + 1) hd)).mpr rfl)
  right_inv p := by rcases p with ⟨k₁, k₂⟩; exact Prod.ext rfl (Nat.add_sub_cancel_left k₁ k₂)

/-- **Unconditional `ℕ × ℕ` Summability Theorem (Erratum #3)**: whenever `[Nonempty s]`,
`ρ.PosDef`, and $\lambda_{\max}(\rho) \le \frac{3}{2}\lambda_{\min}(\rho)$, the double series
`sigmaRepairedTerm η L ρ` is unconditionally summable over `ℕ × ℕ`. -/
theorem summable_sigmaRepairedTerm {s : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    (η : ℝ) (L : Matrix s s ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.PosDef)
    (hratio : hρ.isHermitian.maxEigenvalue ≤ (3 / 2 : ℝ) * hρ.isHermitian.minEigenvalue) :
    Summable (Function.uncurry (sigmaRepairedTerm η L ρ)) := by
  set U : Matrix s s ℂ := ↑hρ.isHermitian.eigenvectorUnitary
  set μ := hρ.isHermitian.eigenvalues
  set D : Matrix s s ℂ := L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ
  set B : Matrix s s ℂ := Uᴴ * D * U
  let C : ℝ := 2 * |η| * ∑ i : s, ∑ j : s, (1 / μ i) * ‖B i j‖ ^ 2
  have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg zero_le_two (abs_nonneg η))
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (one_div_nonneg.mpr (hρ.eigenvalues_pos i).le) (sq_nonneg _))
  have heig_bound (i j : s) : |((μ i - μ j) / μ i)| ≤ 1 / 2 := by
    have hμi : 0 < μ i := hρ.eigenvalues_pos i
    have hmin_i := hρ.isHermitian.minEigenvalue_le_eigenvalues i
    have hmax_i := hρ.isHermitian.eigenvalues_le_maxEigenvalue i
    have hmin_j := hρ.isHermitian.minEigenvalue_le_eigenvalues j
    have hmax_j := hρ.isHermitian.eigenvalues_le_maxEigenvalue j
    rw [abs_div, abs_of_pos hμi, div_le_iff₀ hμi, abs_le]; constructor <;> linarith
  have hfiber_bound (d : ℕ) :
      ∑ k : Fin (d + 1), ‖sigmaRepairedTerm η L ρ k.1 (d - k.1)‖ ≤
        C * (1 / (((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ))) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ‖sigmaRepairedTerm η L ρ k (d - k)‖)]
    have hterm (k : ℕ) (hk : k ∈ Finset.range (d + 1)) :
        ‖sigmaRepairedTerm η L ρ k (d - k)‖ ≤
          ∑ i : s, ∑ j : s, ((d.choose k : ℝ) / ((k : ℝ) + 1)) *
            (|η| * (1 / ((d + 2 : ℕ) : ℝ)) * (1 / μ i) * |((μ i - μ j) / μ i)| ^ d *
              ‖B i j‖ ^ 2) := by
      have hkd : k + (d - k) = d := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      rw [sigmaRepairedTerm_eq_sum_eigenbasis η L hρ k (d - k), hkd, Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have hμi : 0 < μ i := hρ.eigenvalues_pos i
      change |η| * |((d.choose k : ℝ) / (((k + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ)) *
          (-1 : ℝ) ^ (k + 1) / μ i ^ (d + 1) * (μ i - μ j) ^ d * ‖B i j‖ ^ 2)| ≤ _
      have hterm_abs :
          |((d.choose k : ℝ) / (((k + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ)) *
              (-1 : ℝ) ^ (k + 1) / μ i ^ (d + 1) * (μ i - μ j) ^ d * ‖B i j‖ ^ 2)| =
            ((d.choose k : ℝ) / ((k : ℝ) + 1)) *
              ((1 / ((d + 2 : ℕ) : ℝ)) * (1 / μ i) * |((μ i - μ j) / μ i)| ^ d * ‖B i j‖ ^ 2) := by
        have hk1 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hd2 : (0 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [abs_mul, abs_mul, abs_div, abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (mul_nonneg hk1 hd2), abs_pow, abs_neg, abs_one, one_pow,
          abs_of_nonneg (pow_nonneg hμi.le _), abs_pow, abs_of_nonneg (sq_nonneg ‖B i j‖),
          pow_succ' (μ i) d, abs_div, div_pow, abs_of_pos hμi,
          show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
        have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
        have hd2_ne : ((d + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hμ_ne : μ i ≠ 0 := hμi.ne'
        field_simp [hk_ne, hd2_ne, hμ_ne]
      rw [hterm_abs]
      exact le_of_eq (by ring)
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_comm] at hsum_le
    simp_rw [Finset.sum_comm (s := Finset.range (d + 1)), ← Finset.sum_mul,
      sum_choose_div_add_one d] at hsum_le
    have hsum_bd :
        (∑ i : s, ∑ j : s, (((2 : ℝ) ^ (d + 1) - 1) / ((d : ℝ) + 1)) *
            (|η| * (1 / ((d + 2 : ℕ) : ℝ)) * (1 / μ i) * |((μ i - μ j) / μ i)| ^ d *
              ‖B i j‖ ^ 2)) ≤
          ∑ i : s, ∑ j : s,
            2 * |η| * ((1 / μ i) * ‖B i j‖ ^ 2) *
              (1 / (((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ))) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have h2_le : ((2 : ℝ) ^ (d + 1) - 1) * |((μ i - μ j) / μ i)| ^ d ≤ 2 := by
        have h1 : (2 : ℝ) ^ (d + 1) - 1 ≤ 2 * (2 : ℝ) ^ d := by rw [pow_succ']; linarith
        have h2 : (2 : ℝ) ^ d * |((μ i - μ j) / μ i)| ^ d ≤ 1 := by
          rw [← mul_pow]; exact pow_le_one₀ (by positivity) (by linarith [heig_bound i j])
        nlinarith [pow_nonneg (abs_nonneg ((μ i - μ j) / μ i)) d]
      have hrem_nn : 0 ≤ |η| * (1 / μ i) * ‖B i j‖ ^ 2 /
          (((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ)) := by
        have := (hρ.eigenvalues_pos i).le; positivity
      rw [show (d : ℝ) + 1 = ((d + 1 : ℕ) : ℝ) by push_cast; ring]
      calc ((2 : ℝ) ^ (d + 1) - 1) / ((d + 1 : ℕ) : ℝ) *
            (|η| * (1 / ((d + 2 : ℕ) : ℝ)) * (1 / μ i) * |((μ i - μ j) / μ i)| ^ d * ‖B i j‖ ^ 2)
          = (((2 : ℝ) ^ (d + 1) - 1) * |((μ i - μ j) / μ i)| ^ d) *
              (|η| * (1 / μ i) * ‖B i j‖ ^ 2 / (((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ))) := by ring
        _ ≤ 2 * (|η| * (1 / μ i) * ‖B i j‖ ^ 2 / (((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right h2_le hrem_nn
        _ = 2 * |η| * ((1 / μ i) * ‖B i j‖ ^ 2) *
              (1 / (((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ))) := by ring
    refine hsum_le.trans (hsum_bd.trans_eq ?_)
    dsimp [C]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hsum_maj : Summable fun d : ℕ ↦ C * (1 / (((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ))) := by
    have h2 : Summable fun d : ℕ ↦ 1 / ((d + 1 : ℕ) : ℝ) ^ 2 :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine (h2.mul_left C).of_nonneg_of_le (fun d ↦ mul_nonneg hC_nn (by positivity)) fun d ↦ ?_
    have h1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hle : ((d + 1 : ℕ) : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (d + 1)
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_one (pow_pos h1 2) ?_) hC_nn
    rw [sq]; exact mul_le_mul_of_nonneg_left hle h1.le
  have hsum_base :
      Summable fun d : ℕ ↦ ∑ k : Fin (d + 1), ‖sigmaRepairedTerm η L ρ k.1 (d - k.1)‖ :=
    Summable.of_nonneg_of_le (fun d ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hfiber_bound
      hsum_maj
  have hsum_sigma_norm : Summable fun q : (Σ d : ℕ, Fin (d + 1)) ↦
      ‖sigmaRepairedTerm η L ρ q.2.1 (q.1 - q.2.1)‖ := by
    rw [summable_sigma_of_nonneg fun _ ↦ norm_nonneg _]
    exact ⟨fun d ↦ (hasSum_fintype _).summable, by simpa only [tsum_fintype] using hsum_base⟩
  exact (sigmaAntidiagEquiv.summable_iff).mp hsum_sigma_norm.of_norm

/-- Unconditional `ℕ × ℕ` summability and `tsum` equality to the spectral Hessian rate under
$\lambda_{\max}(\rho) \le \frac{3}{2}\lambda_{\min}(\rho)$. -/
theorem tsum_sigmaRepairedTerm_eq {s : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    {η : ℝ} (hη : 0 ≤ η) (L : Matrix s s ℂ) {ρ : Matrix s s ℂ} (hρ : ρ.PosDef)
    (hratio : hρ.isHermitian.maxEigenvalue ≤ (3 / 2 : ℝ) * hρ.isHermitian.minEigenvalue) :
    Summable (Function.uncurry (sigmaRepairedTerm η L ρ)) ∧
      (∑' p : ℕ × ℕ, sigmaRepairedTerm η L ρ p.1 p.2) =
        (1 / 2 : ℝ) * RCLike.re (Matrix.traceSpectralHessianCLM Real.negMulLog (hermProjCLM ρ)
          (hermProjCLM ((Real.sqrt η : ℂ) • (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ)))
          (hermProjCLM ((Real.sqrt η : ℂ) •
            (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ)))) := by
  have hs := summable_sigmaRepairedTerm η L hρ hratio
  have hanti := (tsum_antidiagonal_sigmaRepairedTerm_eq hη L hρ
    (hratio.trans (by linarith [hρ.minEigenvalue_pos]))).2
  have hs_sigma : Summable fun q : (Σ d : ℕ, Fin (d + 1)) ↦
      sigmaRepairedTerm η L ρ q.2.1 (q.1 - q.2.1) := (sigmaAntidiagEquiv.summable_iff).mpr hs
  have htsum_eq :
      (∑' p : ℕ × ℕ, sigmaRepairedTerm η L ρ p.1 p.2) =
      ∑' d : ℕ, ∑ k ∈ Finset.range (d + 1), sigmaRepairedTerm η L ρ k (d - k) := by
    calc (∑' p : ℕ × ℕ, sigmaRepairedTerm η L ρ p.1 p.2)
        = ∑' q : (Σ d : ℕ, Fin (d + 1)), sigmaRepairedTerm η L ρ q.2.1 (q.1 - q.2.1) := by
          simpa [Function.uncurry, sigmaAntidiagEquiv] using
            (sigmaAntidiagEquiv.tsum_eq (Function.uncurry (sigmaRepairedTerm η L ρ))).symm
      _ = ∑' d : ℕ, ∑' k : Fin (d + 1), sigmaRepairedTerm η L ρ k.1 (d - k.1) :=
          hs_sigma.tsum_sigma' fun d ↦ (hasSum_fintype _).summable
      _ = ∑' d : ℕ, ∑ k ∈ Finset.range (d + 1), sigmaRepairedTerm η L ρ k (d - k) :=
          tsum_congr fun d ↦ by
            rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun k ↦ sigmaRepairedTerm η L ρ k (d - k))]
  exact ⟨hs, htsum_eq.trans hanti⟩

end ConvergenceTheorems

end Papers.arxiv_2407_06378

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

public import PaperLib.Analysis.Matrix.SpectralFunction
public import Papers.arxiv_2407_06378.PaychaEntropySeries
public import Papers.arxiv_2407_06378.PaychaFormula
public import Papers.arxiv_2407_06378.UnconditionalEntropy

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Concrete `Fin 2` Witnesses for the Paycha Entropy Series (Errata #2 and #3)

Concrete `Fin 2` counterexamples and boundary witnesses for the Paycha series
`sigmaPrintedTerm` and `sigmaRepairedTerm` (`PaychaEntropySeries.lean`) from John E. Gough and
Nina H. Amini, *An Exact Formula for Quantum Entropy Production along Quantum Trajectories*
(`arXiv:2407.06378v2`, `main.tex`, ll. 132–155, ll. 641, 665–670):

- **Erratum #2 (`sigmaPrintedTerm_ne_repaired_fin2_one`,
  `sigmaPrintedTerm_ne_repaired_fin2_pauliZ`)**: for `L = 1`, `ρ = (1/2) • 1` (and for `L = σ_z`,
  `ρ = diag(2/3, 1/3)`), the omitted `-(homodyneSignal L ρ) • ρ` shift produces a nonzero $(0, 0)$
  discrepancy (`-2 ≠ 0` and `-2 ≠ -16/9`, respectively), while `sigmaRepairedTerm` matches the exact
  spectral-Hessian entropy production rate.
- **Erratum #3 (`exists_not_summable_antidiagonal_sigmaRepairedTerm`,
  `exists_summable_antidiagonal_not_summable_prod_sigmaRepairedTerm`)**: at `L = σ_x`,
  `ρ = diag(1/5, 4/5)`, neither the antidiagonal sum nor the unconditional `ℕ × ℕ` series is
  summable; at the sharp threshold `ρ = diag(1/3, 2/3)`
  ($\lambda_{\max}(\rho) = 2\lambda_{\min}(\rho)$), antidiagonal summation converges to the exact
  spectral-Hessian rate `-3 * Real.log 2` while unconditional `ℕ × ℕ` summation diverges.
-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder NNReal
open scoped Topology

namespace Papers.arxiv_2407_06378

private lemma isHermitian_diagonal_of_real {n : Type*} [DecidableEq n] (v : n → ℝ) :
    (Matrix.diagonal (fun i ↦ (v i : ℂ))).IsHermitian := by
  ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]

private lemma posDef_diagonal_of_real {n : Type*} [DecidableEq n]
    {v : n → ℝ} (hv : ∀ i, 0 < v i) :
    (Matrix.diagonal (fun i ↦ (v i : ℂ))).PosDef := by
  rw [Matrix.posDef_diagonal_iff]; exact fun i ↦ Complex.pos_iff.mpr ⟨hv i, rfl⟩

private lemma isDensityMatrix_diagonal_fin2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    (Matrix.diagonal (fun i : Fin 2 ↦ (![a, b] i : ℂ))).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> exact Complex.nonneg_iff.mpr ⟨by assumption, rfl⟩
  · simp only [Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact_mod_cast hab

private lemma minEigenvalue_congr {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℂ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.minEigenvalue = hB.minEigenvalue := by
  subst h; rfl

private lemma maxEigenvalue_congr {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℂ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

private lemma minEigenvalue_diag_fin2 (a b : ℝ) :
    (isHermitian_diagonal_of_real ![a, b]).minEigenvalue = min a b := by
  have hH := isHermitian_diagonal_of_real ![a, b]
  have htr : RCLike.re (Matrix.diagonal (fun i ↦ ((![a, b] i : ℝ) : ℂ))).trace = a + b := by
    simp [Matrix.trace, Fin.sum_univ_two]
  have hdt : RCLike.re (Matrix.diagonal (fun i ↦ ((![a, b] i : ℝ) : ℂ))).det = a * b := by
    simp [Fin.prod_univ_two]
  rw [hH.minEigenvalue_fin_two, htr, hdt, show (a + b) ^ 2 - 4 * (a * b) = (b - a) ^ 2 by ring,
    Real.sqrt_sq_eq_abs]
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_left h]; ring
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_right h]; ring

private lemma maxEigenvalue_diag_fin2 (a b : ℝ) :
    (isHermitian_diagonal_of_real ![a, b]).maxEigenvalue = max a b := by
  have hH := isHermitian_diagonal_of_real ![a, b]
  have htr : RCLike.re (Matrix.diagonal (fun i ↦ ((![a, b] i : ℝ) : ℂ))).trace = a + b := by
    simp [Matrix.trace, Fin.sum_univ_two]
  have hdt : RCLike.re (Matrix.diagonal (fun i ↦ ((![a, b] i : ℝ) : ℂ))).det = a * b := by
    simp [Fin.prod_univ_two]
  rw [hH.maxEigenvalue_fin_two, htr, hdt, show (a + b) ^ 2 - 4 * (a * b) = (b - a) ^ 2 by ring,
    Real.sqrt_sq_eq_abs]
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right h]; ring
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left h]; ring

private def witnessSigmaX : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private def antiDiag2 (u v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else if i = 0 then u else v

private lemma adIter_diag_pauliX (a b : ℝ) (k : ℕ) :
    adIter k (Matrix.diagonal (fun i ↦ (![a, b] i : ℂ))) witnessSigmaX =
      antiDiag2 (((a - b : ℝ) : ℂ) ^ k) (((b - a : ℝ) : ℂ) ^ k) := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [witnessSigmaX, antiDiag2]
  | succ k ih =>
    rw [adIter_succ_apply, adOp_def, ih]
    ext i j; rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [antiDiag2, pow_succ] <;> ring

private lemma homodyneSignal_diag_pauliX (a b : ℝ) :
    homodyneSignal witnessSigmaX (Matrix.diagonal (fun i ↦ (![a, b] i : ℂ))) = 0 := by
  have hL : witnessSigmaXᴴ = witnessSigmaX := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessSigmaX]
  rw [homodyneSignal_def, hL]
  simp [witnessSigmaX, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]

private lemma sigmaRepairedTerm_diag_pauliX {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (k₁ k₂ : ℕ) :
    sigmaRepairedTerm 1 witnessSigmaX (Matrix.diagonal (fun i ↦ (![a, b] i : ℂ))) k₁ k₂ =
      (((k₁ + k₂).choose k₁ : ℝ) / (((k₁ + 1 : ℕ) : ℝ) * ((k₁ + k₂ + 2 : ℕ) : ℝ))) *
        ((-1 : ℝ) ^ (k₁ + 1) * ((1 / a) * ((a - b) / a) ^ (k₁ + k₂) +
          (1 / b) * ((b - a) / b) ^ (k₁ + k₂))) := by
  set ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun i ↦ (![a, b] i : ℂ))
  have hD : witnessSigmaX * ρ + ρ * witnessSigmaXᴴ -
      (homodyneSignal witnessSigmaX ρ : ℂ) • ρ = witnessSigmaX := by
    have hL : witnessSigmaXᴴ = witnessSigmaX := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [witnessSigmaX]
    rw [homodyneSignal_diag_pauliX a b, hL, Complex.ofReal_zero, zero_smul, sub_zero]
    ext i j; rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j
    · simp [witnessSigmaX]
    · have hba : ((b : ℂ) + a) = 1 := by exact_mod_cast (add_comm b a).trans hab
      simpa [witnessSigmaX] using hba
    · have hab' : ((a : ℂ) + b) = 1 := by exact_mod_cast hab
      simpa [witnessSigmaX] using hab'
    · simp [witnessSigmaX]
  have hρinv : -ρ⁻¹ = Matrix.diagonal (fun i ↦ (-(![a, b] i)⁻¹ : ℂ)) := by
    have hr : ρ * Matrix.diagonal (fun i ↦ ((![a, b] i : ℝ) : ℂ)⁻¹) = 1 := by
      ext i j; rw [Matrix.diagonal_mul_diagonal]
      fin_cases i <;> fin_cases j
      · simpa using mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne')
      · simp
      · simp
      · simpa using mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hb.ne')
    rw [Matrix.inv_eq_right_inv hr, ← Matrix.diagonal_neg]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hpow : (-ρ⁻¹) ^ (k₁ + k₂ + 1) =
      Matrix.diagonal (fun i ↦ (-(![a, b] i : ℂ)⁻¹) ^ (k₁ + k₂ + 1)) := by
    rw [hρinv, Matrix.diagonal_pow]; simp
  have hentry {x y : ℝ} (hx : x ≠ 0) :
      (-(x : ℂ)⁻¹) ^ (k₁ + k₂ + 1) *
        (((x - y : ℝ) : ℂ) ^ k₁ * ((y - x : ℝ) : ℂ) ^ k₂) =
      (-1 : ℂ) ^ (k₁ + 1) * ((1 / (x : ℂ)) * (((x - y : ℝ) : ℂ) / x) ^ (k₁ + k₂)) := by
    have hxℂ : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    have hyx : ((y - x : ℝ) : ℂ) ^ k₂ = (-1 : ℂ) ^ k₂ * ((x - y : ℝ) : ℂ) ^ k₂ := by
      rw [show (y - x : ℝ) = -1 * (x - y) by ring]; push_cast; rw [mul_pow]
    have hsign : (-1 : ℂ) ^ (k₁ + k₂ + 1) * (-1 : ℂ) ^ k₂ = (-1 : ℂ) ^ (k₁ + 1) := by
      rw [← pow_add, show k₁ + k₂ + 1 + k₂ = (k₁ + 1) + 2 * k₂ by omega, pow_add, pow_mul,
        neg_one_sq, one_pow, mul_one]
    rw [neg_eq_neg_one_mul, mul_pow, inv_pow, hyx, div_pow, pow_succ' (x : ℂ) (k₁ + k₂)]
    calc (-1 : ℂ) ^ (k₁ + k₂ + 1) * ((x : ℂ) * (x : ℂ) ^ (k₁ + k₂))⁻¹ *
          (((x - y : ℝ) : ℂ) ^ k₁ * ((-1 : ℂ) ^ k₂ * ((x - y : ℝ) : ℂ) ^ k₂))
        = ((-1 : ℂ) ^ (k₁ + k₂ + 1) * (-1 : ℂ) ^ k₂) *
            (((x - y : ℝ) : ℂ) ^ k₁ * ((x - y : ℝ) : ℂ) ^ k₂) *
            ((x : ℂ) * (x : ℂ) ^ (k₁ + k₂))⁻¹ := by ring
      _ = (-1 : ℂ) ^ (k₁ + 1) * ((x - y : ℝ) : ℂ) ^ (k₁ + k₂) *
            ((x : ℂ) * (x : ℂ) ^ (k₁ + k₂))⁻¹ := by
          rw [hsign, ← pow_add ((x - y : ℝ) : ℂ) k₁ k₂]
      _ = (-1 : ℂ) ^ (k₁ + 1) * ((1 / (x : ℂ)) *
            (((x - y : ℝ) : ℂ) ^ (k₁ + k₂) / (x : ℂ) ^ (k₁ + k₂))) := by
          field_simp [hxℂ]
  rw [sigmaRepairedTerm_apply, hD, adIter_diag_pauliX, adIter_diag_pauliX, hpow]
  have htr :
      (Matrix.diagonal (fun i ↦ (-(![a, b] i : ℂ)⁻¹) ^ (k₁ + k₂ + 1)) *
        antiDiag2 (((a - b : ℝ) : ℂ) ^ k₁) (((b - a : ℝ) : ℂ) ^ k₁) *
        antiDiag2 (((a - b : ℝ) : ℂ) ^ k₂) (((b - a : ℝ) : ℂ) ^ k₂)).trace =
      (((-1 : ℝ) ^ (k₁ + 1) * ((1 / a) * ((a - b) / a) ^ (k₁ + k₂) +
        (1 / b) * ((b - a) / b) ^ (k₁ + k₂)) : ℝ) : ℂ) := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, antiDiag2, Matrix.of_apply,
      Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero,
      zero_mul, zero_add, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_assoc, hentry (y := b) ha.ne', mul_assoc, hentry (y := a) hb.ne']
    push_cast; ring
  rw [htr, RCLike.re_eq_complex_re, Complex.ofReal_re, one_mul]

private lemma antidiag_sigmaRepairedTerm_diag_pauliX {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (d : ℕ) :
    ∑ k ∈ Finset.range (d + 1), sigmaRepairedTerm 1 witnessSigmaX
        (Matrix.diagonal (fun i ↦ (![a, b] i : ℂ))) k (d - k) =
      (1 / a) * (-((a - b) / a) ^ d / (((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ))) +
        (1 / b) * (-((b - a) / b) ^ d / (((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ))) := by
  have hterm (k : ℕ) (hk : k ∈ Finset.range (d + 1)) :
      sigmaRepairedTerm 1 witnessSigmaX
          (Matrix.diagonal (fun i ↦ (![a, b] i : ℂ))) k (d - k) =
        ((d.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1)) *
          (-(1 / ((d + 2 : ℕ) : ℝ)) *
            ((1 / a) * ((a - b) / a) ^ d + (1 / b) * ((b - a) / b) ^ d)) := by
    have hkd : k + (d - k) = d := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hd2 : ((d + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [sigmaRepairedTerm_diag_pauliX ha hb hab k (d - k), hkd, pow_succ' (-1 : ℝ) k, hcast]
    field_simp [hk1, hd2, ha.ne', hb.ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_choose_neg_one_pow_div_add_one d,
    show (d : ℝ) + 1 = ((d + 1 : ℕ) : ℝ) by push_cast; ring]
  ring

private lemma not_summable_of_cofinite_abs_ge_one {α : Type*} {f : α → ℝ}
    (h : ∃ᶠ x in Filter.cofinite, 1 ≤ |f x|) : ¬ Summable f := by
  intro hs
  have hev : ∀ᶠ x in Filter.cofinite, |f x| < 1 := by
    simpa [Real.norm_eq_abs] using
      hs.tendsto_cofinite_zero.eventually (Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨x, hx1, hx2⟩ := (h.and_eventually hev).exists
  linarith

/-- **Erratum #2 Concrete Witness (`L = 1`, `ρ = (1/2) • 1`)**: `homodyneSignal L ρ = 2`,
every repaired term vanishes, the Hessian entropy rate is `0`, while
`sigmaPrintedTerm 1 L ρ 0 0 = -2`. -/
theorem sigmaPrintedTerm_ne_repaired_fin2_one :
    let L : Matrix (Fin 2) (Fin 2) ℂ := 1
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • 1
    ρ.PosDef ∧ ρ.IsDensityMatrix ∧ homodyneSignal L ρ = 2 ∧
      (∀ k₁ k₂ : ℕ, sigmaRepairedTerm 1 L ρ k₁ k₂ = 0) ∧
      ((1 / 2 : ℝ) * RCLike.re (Matrix.traceSpectralHessianCLM Real.negMulLog (hermProjCLM ρ)
        (hermProjCLM ((Real.sqrt 1 : ℂ) • (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ)))
        (hermProjCLM ((Real.sqrt 1 : ℂ) •
          (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ)))) = 0) ∧
      sigmaPrintedTerm 1 L ρ 0 0 = -2 ∧
      sigmaPrintedTerm 1 L ρ 0 0 ≠ sigmaRepairedTerm 1 L ρ 0 0 := by
  dsimp only
  have hρ_eq : ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      Matrix.diagonal (fun i : Fin 2 ↦ (![(1 / 2 : ℝ), 1 / 2] i : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hρ_pd : ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef := by
    rw [hρ_eq]; exact posDef_diagonal_of_real fun i ↦ by fin_cases i <;> norm_num
  have hρ_dm : ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsDensityMatrix := by
    rw [hρ_eq]; exact isDensityMatrix_diagonal_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hsig : homodyneSignal (1 : Matrix (Fin 2) (Fin 2) ℂ) ((1 / 2 : ℂ) • 1) = 2 := by
    simp only [homodyneSignal_def, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_smul,
      ← two_smul ℂ, smul_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul, RCLike.re_eq_complex_re, Complex.mul_re]
    norm_num
  have hD : (1 : Matrix (Fin 2) (Fin 2) ℂ) * ((1 / 2 : ℂ) • 1) + ((1 / 2 : ℂ) • 1) * (1)ᴴ -
      (homodyneSignal (1 : Matrix (Fin 2) (Fin 2) ℂ) ((1 / 2 : ℂ) • 1) : ℂ) •
        ((1 / 2 : ℂ) • 1) = 0 := by
    rw [hsig]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hrep : ∀ k₁ k₂ : ℕ, sigmaRepairedTerm 1 (1 : Matrix (Fin 2) (Fin 2) ℂ)
      ((1 / 2 : ℂ) • 1) k₁ k₂ = 0 := fun k₁ k₂ ↦ by rw [sigmaRepairedTerm_apply, hD]; simp
  have hhess : (1 / 2 : ℝ) * RCLike.re (Matrix.traceSpectralHessianCLM Real.negMulLog
      (hermProjCLM ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))
      (hermProjCLM ((Real.sqrt 1 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) * ((1 / 2 : ℂ) • 1) +
        ((1 / 2 : ℂ) • 1) * (1)ᴴ -
        (homodyneSignal (1 : Matrix (Fin 2) (Fin 2) ℂ) ((1 / 2 : ℂ) • 1) : ℂ) •
          ((1 / 2 : ℂ) • 1))))
      (hermProjCLM ((Real.sqrt 1 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) * ((1 / 2 : ℂ) • 1) +
        ((1 / 2 : ℂ) • 1) * (1)ᴴ -
        (homodyneSignal (1 : Matrix (Fin 2) (Fin 2) ℂ) ((1 / 2 : ℂ) • 1) : ℂ) •
          ((1 / 2 : ℂ) • 1))))) = 0 := by
    have hzero : hermProjCLM ((Real.sqrt 1 : ℂ) •
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) * ((1 / 2 : ℂ) • 1) + ((1 / 2 : ℂ) • 1) * (1)ᴴ -
        (homodyneSignal (1 : Matrix (Fin 2) (Fin 2) ℂ) ((1 / 2 : ℂ) • 1) : ℂ) •
          ((1 / 2 : ℂ) • 1))) = 0 := by
      rw [hD, smul_zero, map_zero]
    rw [hzero, map_zero]; simp
  have hpr : sigmaPrintedTerm 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) ((1 / 2 : ℂ) • 1) 0 0 = -2 := by
    have h0 := sigmaRepairedTerm_zero_zero 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) hρ_pd hρ_dm
    rw [hrep 0 0, hsig] at h0; linarith
  exact ⟨hρ_pd, hρ_dm, hsig, hrep, hhess, hpr, by rw [hpr, hrep 0 0]; norm_num⟩

/-- **Erratum #2 Concrete Witness (`L = σ_z`, `ρ = diag(2/3, 1/3)`)**: all off-`(0, 0)` terms
vanish, `sigmaRepairedTerm 1 L ρ 0 0 = -16 / 9` equals the exact spectral Hessian rate, whereas
`sigmaPrintedTerm 1 L ρ 0 0 = -2 ≠ -16 / 9`. -/
theorem sigmaPrintedTerm_ne_repaired_fin2_pauliZ :
    let L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(2 / 3 : ℂ), 1 / 3]
    ρ.PosDef ∧ ρ.IsDensityMatrix ∧ homodyneSignal L ρ = 2 / 3 ∧
      (∀ k₁ k₂ : ℕ, (k₁, k₂) ≠ (0, 0) → sigmaRepairedTerm 1 L ρ k₁ k₂ = 0) ∧
      sigmaRepairedTerm 1 L ρ 0 0 = -(16 / 9 : ℝ) ∧
      ((1 / 2 : ℝ) * RCLike.re (Matrix.traceSpectralHessianCLM Real.negMulLog (hermProjCLM ρ)
        (hermProjCLM ((Real.sqrt 1 : ℂ) • (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ)))
        (hermProjCLM ((Real.sqrt 1 : ℂ) •
          (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ)))) = -(16 / 9 : ℝ)) ∧
      sigmaPrintedTerm 1 L ρ 0 0 = -2 ∧
      sigmaPrintedTerm 1 L ρ 0 0 ≠ sigmaRepairedTerm 1 L ρ 0 0 := by
  dsimp only
  set L : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  set ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(2 / 3 : ℂ), 1 / 3]
  have hρ_diag : ρ = Matrix.diagonal (fun i : Fin 2 ↦ (![(2 / 3 : ℝ), 1 / 3] i : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ]
  have hρ_pd : ρ.PosDef := by
    rw [hρ_diag]; exact posDef_diagonal_of_real fun i ↦ by fin_cases i <;> norm_num
  have hρ_dm : ρ.IsDensityMatrix := by
    rw [hρ_diag]; exact isDensityMatrix_diagonal_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hL : Lᴴ = L := by ext i j; fin_cases i <;> fin_cases j <;> simp [L]
  have hsig : homodyneSignal L ρ = 2 / 3 := by
    rw [homodyneSignal_def, hL]
    simp only [L, ρ, Matrix.mul_add, Matrix.diagonal_mul_diagonal, RCLike.re_eq_complex_re]
    norm_num [Matrix.trace, Fin.sum_univ_two]
  have hcomm : Commute ρ (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ) := by
    rw [Commute, SemiconjBy]; ext i j
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, L, ρ]
    fin_cases i <;> fin_cases j <;> simp
  have hoff : ∀ k₁ k₂ : ℕ, (k₁, k₂) ≠ (0, 0) → sigmaRepairedTerm 1 L ρ k₁ k₂ = 0 := by
    intro k₁ k₂ hk
    have had1 (k : ℕ) (hkpos : 1 ≤ k) :
        adIter k ρ (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ) = 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hkpos
      rw [adIter_succ_apply', adOp_def, sub_eq_zero.mpr hcomm.eq, adIter_zero_right]
    rw [sigmaRepairedTerm_apply]
    rcases Nat.eq_zero_or_pos k₁ with rfl | hk₁
    · have hk₂ : 1 ≤ k₂ := by by_contra hlt; exact hk (Prod.ext rfl (by omega))
      rw [had1 k₂ hk₂, Matrix.mul_zero, Matrix.trace_zero, map_zero, mul_zero, mul_zero]
    · rw [had1 k₁ hk₁, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero, map_zero,
        mul_zero, mul_zero]
  have h00 : sigmaRepairedTerm 1 L ρ 0 0 = -(16 / 9 : ℝ) := by
    have hD : L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ =
        Matrix.diagonal ![(8 / 9 : ℂ), -(8 / 9 : ℂ)] := by
      rw [hsig, hL]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [L, ρ, Matrix.diagonal_mul_diagonal] <;> norm_num
    have hρinv : -ρ⁻¹ = Matrix.diagonal ![-(3 / 2 : ℂ), -(3 : ℂ)] := by
      have hr : ρ * Matrix.diagonal ![(3 / 2 : ℂ), (3 : ℂ)] = 1 := by
        ext i j; rw [Matrix.diagonal_mul_diagonal]
        fin_cases i <;> fin_cases j <;> simp
      rw [Matrix.inv_eq_right_inv hr]; ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [sigmaRepairedTerm_apply, hD, adIter_zero, pow_one, hρinv]
    simp only [Nat.choose_self, Nat.cast_one, zero_add, Nat.cast_ofNat, one_mul,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.re_eq_complex_re]
    norm_num
  have hhess : (1 / 2 : ℝ) * RCLike.re (Matrix.traceSpectralHessianCLM Real.negMulLog
      (hermProjCLM ρ)
      (hermProjCLM ((Real.sqrt 1 : ℂ) • (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ)))
      (hermProjCLM ((Real.sqrt 1 : ℂ) • (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ)))) =
      -(16 / 9 : ℝ) := by
    let ρ' : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal (fun i : Fin 2 ↦ (![(2 / 3 : ℝ), 1 / 3] i : ℂ))
    have hρ_pd' : ρ'.PosDef := posDef_diagonal_of_real fun i ↦ by fin_cases i <;> norm_num
    have hmin : hρ_pd'.isHermitian.minEigenvalue = 1 / 3 := by
      rw [minEigenvalue_diag_fin2 (2 / 3) (1 / 3)]; norm_num
    have hmax : hρ_pd'.isHermitian.maxEigenvalue = 2 / 3 := by
      rw [maxEigenvalue_diag_fin2 (2 / 3) (1 / 3)]; norm_num
    have hmin_eq : hρ_pd.isHermitian.minEigenvalue = hρ_pd'.isHermitian.minEigenvalue :=
      minEigenvalue_congr hρ_diag hρ_pd.isHermitian hρ_pd'.isHermitian
    have hmax_eq : hρ_pd.isHermitian.maxEigenvalue = hρ_pd'.isHermitian.maxEigenvalue :=
      maxEigenvalue_congr hρ_diag hρ_pd.isHermitian hρ_pd'.isHermitian
    have hratio : hρ_pd.isHermitian.maxEigenvalue ≤ 2 * hρ_pd.isHermitian.minEigenvalue := by
      rw [hmin_eq, hmax_eq, hmin, hmax]; norm_num
    have hs1 := hasSum_antidiagonal_sigmaRepairedTerm zero_le_one L hρ_pd hratio
    have hs2 : HasSum (fun d : ℕ ↦ ∑ k ∈ Finset.range (d + 1), sigmaRepairedTerm 1 L ρ k (d - k))
        (-(16 / 9 : ℝ)) := by
      rw [← show (∑ k ∈ Finset.range (0 + 1), sigmaRepairedTerm 1 L ρ k (0 - k)) =
          -(16 / 9 : ℝ) by simpa using h00]
      refine hasSum_single 0 fun d hd ↦ Finset.sum_eq_zero fun k _ ↦ hoff k (d - k) ?_
      intro h0
      exact hd (by have h1 := (Prod.ext_iff.mp h0).1; have h2 := (Prod.ext_iff.mp h0).2; omega)
    exact hs1.unique hs2
  have hpr : sigmaPrintedTerm 1 L ρ 0 0 = -2 := by
    have h0 := sigmaRepairedTerm_zero_zero 1 L hρ_pd hρ_dm
    rw [h00, hsig] at h0; linarith
  exact ⟨hρ_pd, hρ_dm, hsig, hoff, h00, hhess, hpr, by rw [hpr, h00]; norm_num⟩

/-- **Erratum #3 Divergence Witness (`diag(1/5, 4/5)`)**: for `L = σ_x` and `ρ = diag(1/5, 4/5)`,
`homodyneSignal L ρ = 0` so `sigmaPrintedTerm` and `sigmaRepairedTerm` coincide, yet neither the
antidiagonal series nor the unconditional `ℕ × ℕ` series is summable. -/
theorem exists_not_summable_antidiagonal_sigmaRepairedTerm :
    ∃ L ρ : Matrix (Fin 2) (Fin 2) ℂ,
      ρ.PosDef ∧ ρ.IsDensityMatrix ∧ homodyneSignal L ρ = 0 ∧
      ¬ Summable (fun d : ℕ ↦ ∑ k ∈ Finset.range (d + 1), sigmaRepairedTerm 1 L ρ k (d - k)) ∧
      ¬ Summable (Function.uncurry (sigmaRepairedTerm 1 L ρ)) ∧
      ¬ Summable (fun d : ℕ ↦ ∑ k ∈ Finset.range (d + 1), sigmaPrintedTerm 1 L ρ k (d - k)) ∧
      ¬ Summable (Function.uncurry (sigmaPrintedTerm 1 L ρ)) := by
  let σx : Matrix (Fin 2) (Fin 2) ℂ := witnessSigmaX
  let ρ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal (fun i : Fin 2 ↦ (![(1 / 5 : ℝ), 4 / 5] i : ℂ))
  have hρ_pd : ρ.PosDef := posDef_diagonal_of_real fun i ↦ by fin_cases i <;> norm_num
  have hρ_dm : ρ.IsDensityMatrix :=
    isDensityMatrix_diagonal_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hsig : homodyneSignal σx ρ = 0 := homodyneSignal_diag_pauliX (1 / 5) (4 / 5)
  have heq_term (k₁ k₂ : ℕ) : sigmaRepairedTerm 1 σx ρ k₁ k₂ = sigmaPrintedTerm 1 σx ρ k₁ k₂ := by
    rw [sigmaRepairedTerm_apply, sigmaPrintedTerm_apply, hsig]; simp
  have hnine (m : ℕ) : (2 * m + 1 : ℝ) * (2 * m + 2 : ℝ) ≤ 5 * (9 : ℝ) ^ m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      calc (2 * ((m + 1 : ℕ) : ℝ) + 1) * (2 * ((m + 1 : ℕ) : ℝ) + 2)
          ≤ 9 * ((2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 2)) := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
        _ ≤ 9 * (5 * (9 : ℝ) ^ m) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 5 * (9 : ℝ) ^ (m + 1) := by rw [pow_succ']; ring
  have hdiag_ge (m : ℕ) :
      1 ≤ |∑ k ∈ Finset.range (2 * m + 1), sigmaRepairedTerm 1 σx ρ k (2 * m - k)| := by
    rw [antidiag_sigmaRepairedTerm_diag_pauliX (by norm_num) (by norm_num) (by norm_num) (2 * m),
      show (1 / (1 / 5 : ℝ)) * (-((1 / 5 - 4 / 5) / (1 / 5)) ^ (2 * m) /
          (((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ))) +
        (1 / (4 / 5 : ℝ)) * (-((4 / 5 - 1 / 5) / (4 / 5)) ^ (2 * m) /
          (((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ))) =
        -(5 * (9 : ℝ) ^ m + (5 / 4 : ℝ) * (3 / 4 : ℝ) ^ (2 * m)) /
          (((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ)) by
        rw [show (1 / 5 - 4 / 5 : ℝ) / (1 / 5) = -3 by norm_num,
          show (-3 : ℝ) ^ (2 * m) = (9 : ℝ) ^ m by rw [pow_mul]; norm_num,
          show (4 / 5 - 1 / 5 : ℝ) / (4 / 5) = 3 / 4 by norm_num]; ring,
      abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_pos (by positivity),
      le_div_iff₀ (by positivity)]
    have hm := hnine m; have hnn : 0 ≤ (5 / 4 : ℝ) * (3 / 4 : ℝ) ^ (2 * m) := by positivity
    push_cast at hm ⊢; linarith
  have hcol_ge (m : ℕ) : 1 ≤ |sigmaRepairedTerm 1 σx ρ 0 (2 * m)| := by
    rw [sigmaRepairedTerm_diag_pauliX (by norm_num) (by norm_num) (by norm_num) 0 (2 * m),
      zero_add, Nat.choose_zero_right, Nat.cast_one, zero_add, pow_one,
      show (1 / 5 - 4 / 5 : ℝ) / (1 / 5) = -3 by norm_num,
      show (-3 : ℝ) ^ (2 * m) = (9 : ℝ) ^ m by rw [pow_mul]; norm_num,
      show (4 / 5 - 1 / 5 : ℝ) / (4 / 5) = 3 / 4 by norm_num,
      show (1 : ℝ) / (1 * ((2 * m + 2 : ℕ) : ℝ)) * (-1 * ((1 / (1 / 5)) * (9 : ℝ) ^ m +
        (1 / (4 / 5)) * (3 / 4 : ℝ) ^ (2 * m))) =
        -(5 * (9 : ℝ) ^ m + (5 / 4 : ℝ) * (3 / 4 : ℝ) ^ (2 * m)) / ((2 * m + 2 : ℕ) : ℝ) by ring,
      abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_pos (by positivity),
      le_div_iff₀ (by positivity)]
    have hm := hnine m
    have hle : ((2 * m + 2 : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
      nlinarith [Nat.cast_nonneg (α := ℝ) (2 * m + 2)]
    have hnn : 0 ≤ (5 / 4 : ℝ) * (3 / 4 : ℝ) ^ (2 * m) := by positivity
    push_cast at hm hle ⊢; linarith
  have hnot_anti : ¬ Summable (fun d : ℕ ↦
      ∑ k ∈ Finset.range (d + 1), sigmaRepairedTerm 1 σx ρ k (d - k)) := fun hs ↦
    not_summable_of_cofinite_abs_ge_one (Filter.Frequently.of_forall hdiag_ge)
      (hs.comp_injective fun m n h ↦ by omega)
  have hnot_prod : ¬ Summable (Function.uncurry (sigmaRepairedTerm 1 σx ρ)) := fun hs ↦
    not_summable_of_cofinite_abs_ge_one (Filter.Frequently.of_forall hcol_ge)
      (hs.comp_injective (i := fun m : ℕ ↦ (0, 2 * m)) fun m n h ↦ by
        dsimp only at h; have := (Prod.ext_iff.mp h).2; omega)
  refine ⟨σx, ρ, hρ_pd, hρ_dm, hsig, hnot_anti, hnot_prod, ?_, ?_⟩
  · simpa only [heq_term] using hnot_anti
  · rwa [show Function.uncurry (sigmaPrintedTerm 1 σx ρ) =
        Function.uncurry (sigmaRepairedTerm 1 σx ρ) from
      funext fun p ↦ (heq_term p.1 p.2).symm]

private lemma two_pow_le_central_binom (n : ℕ) : 2 ^ n ≤ (2 * n).choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (n + 1) * (2 * n + 2).choose (n + 1) = (2 * n + 2) * (2 * n + 1).choose n := by
      simpa [mul_comm] using (Nat.add_one_mul_choose_eq (2 * n + 1) n).symm
    have h2 : (n + 1) * (2 * n + 1).choose n = (2 * n + 1) * (2 * n).choose n := by
      have hsym : (2 * n + 1).choose n = (2 * n + 1).choose (n + 1) := by
        rw [← Nat.choose_symm (by omega : n + 1 ≤ 2 * n + 1)]
        congr 1; omega
      rw [hsym, mul_comm]; exact (Nat.add_one_mul_choose_eq (2 * n) n).symm
    have hmul : (n + 1) * (n + 1) * (2 * (n + 1)).choose (n + 1) =
        (2 * n + 2) * (2 * n + 1) * (2 * n).choose n := by
      calc (n + 1) * (n + 1) * (2 * (n + 1)).choose (n + 1)
          = (n + 1) * ((n + 1) * (2 * n + 2).choose (n + 1)) := by ring_nf
        _ = (n + 1) * ((2 * n + 2) * (2 * n + 1).choose n) := by rw [h1]
        _ = (2 * n + 2) * ((n + 1) * (2 * n + 1).choose n) := by ring
        _ = (2 * n + 2) * (2 * n + 1) * (2 * n).choose n := by rw [h2]; ring
    have hge : 2 * ((n + 1) * (n + 1)) * (2 * n).choose n ≤
        (2 * n + 2) * (2 * n + 1) * (2 * n).choose n := Nat.mul_le_mul_right _ (by nlinarith)
    have hle : 2 * (2 * n).choose n ≤ (2 * (n + 1)).choose (n + 1) := by
      refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n))
      linarith
    calc 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      _ ≤ 2 * (2 * n).choose n := Nat.mul_le_mul_left 2 ih
      _ ≤ (2 * (n + 1)).choose (n + 1) := hle

private lemma diag_denom_le_two_pow_two_mul {m : ℕ} (hm : 4 ≤ m) :
    (2 * m + 1) * (4 * m + 2) ≤ 2 ^ (2 * m) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    calc (2 * (m + 1) + 1) * (4 * (m + 1) + 2)
        ≤ 4 * ((2 * m + 1) * (4 * m + 2)) := by nlinarith
      _ ≤ 4 * 2 ^ (2 * m) := Nat.mul_le_mul_left 4 ih
      _ = 2 ^ (2 * (m + 1)) := by rw [Nat.mul_add, pow_add]; ring

/-- **Erratum #3 Boundary Witness (`diag(1/3, 2/3)`)**: at the sharp threshold
$\lambda_{\max}(\rho) = 2\lambda_{\min}(\rho)$, the antidiagonal series converges to the exact
spectral Hessian rate `-3 * Real.log 2`, yet the unconditional `ℕ × ℕ` double series diverges. -/
theorem exists_summable_antidiagonal_not_summable_prod_sigmaRepairedTerm :
    ∃ (L ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.PosDef),
      ρ.IsDensityMatrix ∧ homodyneSignal L ρ = 0 ∧
      hρ.isHermitian.maxEigenvalue = 2 * hρ.isHermitian.minEigenvalue ∧
      HasSum (fun d : ℕ ↦ ∑ k ∈ Finset.range (d + 1), sigmaRepairedTerm 1 L ρ k (d - k))
        (-3 * Real.log 2) ∧
      ((1 / 2 : ℝ) * RCLike.re (Matrix.traceSpectralHessianCLM Real.negMulLog (hermProjCLM ρ)
        (hermProjCLM ((Real.sqrt 1 : ℂ) • (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ)))
        (hermProjCLM ((Real.sqrt 1 : ℂ) •
          (L * ρ + ρ * Lᴴ - (homodyneSignal L ρ : ℂ) • ρ)))) = -3 * Real.log 2) ∧
      ¬ Summable (Function.uncurry (sigmaRepairedTerm 1 L ρ)) ∧
      ¬ Summable (Function.uncurry (sigmaPrintedTerm 1 L ρ)) := by
  let σx : Matrix (Fin 2) (Fin 2) ℂ := witnessSigmaX
  let ρ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal (fun i : Fin 2 ↦ (![(1 / 3 : ℝ), 2 / 3] i : ℂ))
  have hρ_pd : ρ.PosDef := posDef_diagonal_of_real fun i ↦ by fin_cases i <;> norm_num
  have hρ_dm : ρ.IsDensityMatrix :=
    isDensityMatrix_diagonal_fin2 (by norm_num) (by norm_num) (by norm_num)
  have hsig : homodyneSignal σx ρ = 0 := homodyneSignal_diag_pauliX (1 / 3) (2 / 3)
  have heq_term (k₁ k₂ : ℕ) : sigmaRepairedTerm 1 σx ρ k₁ k₂ = sigmaPrintedTerm 1 σx ρ k₁ k₂ := by
    rw [sigmaRepairedTerm_apply, sigmaPrintedTerm_apply, hsig]; simp
  have hratio_eq : hρ_pd.isHermitian.maxEigenvalue = 2 * hρ_pd.isHermitian.minEigenvalue := by
    rw [minEigenvalue_diag_fin2 (1 / 3) (2 / 3), maxEigenvalue_diag_fin2 (1 / 3) (2 / 3)]; norm_num
  have hanti_val (d : ℕ) :
      ∑ k ∈ Finset.range (d + 1), sigmaRepairedTerm 1 σx ρ k (d - k) =
        3 * (-(-1 : ℝ) ^ d / (((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ))) +
          (3 / 2 : ℝ) * (-(1 / 2 : ℝ) ^ d / (((d + 1 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ))) := by
    rw [antidiag_sigmaRepairedTerm_diag_pauliX (by norm_num) (by norm_num) (by norm_num) d,
      show (1 / 3 - 2 / 3 : ℝ) / (1 / 3) = -1 by norm_num,
      show (2 / 3 - 1 / 3 : ℝ) / (2 / 3) = 1 / 2 by norm_num]
    ring
  have hs1 := (hasSum_neg_pow_div_mul_add_one_add_two (x := -1)
    (by norm_num) (by norm_num)).mul_left 3
  have hs2 := (hasSum_neg_pow_div_mul_add_one_add_two (x := 1 / 2)
    (by norm_num) (by norm_num)).mul_left (3 / 2)
  have hval_eq :
      3 * (if (-1 : ℝ) = 0 then -(1 / 2 : ℝ)
        else -(((1 - (-1 : ℝ)) * Real.log (1 - (-1 : ℝ)) + (-1 : ℝ)) / (-1 : ℝ) ^ 2)) +
      (3 / 2 : ℝ) * (if (1 / 2 : ℝ) = 0 then -(1 / 2 : ℝ)
        else -(((1 - (1 / 2 : ℝ)) * Real.log (1 - (1 / 2 : ℝ)) + (1 / 2 : ℝ)) /
          (1 / 2 : ℝ) ^ 2)) = -3 * Real.log 2 := by
    simp only [show (-1 : ℝ) ≠ 0 by norm_num, ↓reduceIte, show (1 / 2 : ℝ) ≠ 0 by norm_num]
    rw [show (1 - (-1 : ℝ)) = 2 by norm_num, show (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num,
      Real.log_inv]
    ring
  have hsum_anti :
      HasSum (fun d : ℕ ↦ ∑ k ∈ Finset.range (d + 1), sigmaRepairedTerm 1 σx ρ k (d - k))
        (-3 * Real.log 2) := by
    rw [← hval_eq]
    exact (hs1.add hs2).congr_fun hanti_val
  have hhess_eq : (1 / 2 : ℝ) * RCLike.re (Matrix.traceSpectralHessianCLM Real.negMulLog
      (hermProjCLM ρ)
      (hermProjCLM ((Real.sqrt 1 : ℂ) • (σx * ρ + ρ * σxᴴ - (homodyneSignal σx ρ : ℂ) • ρ)))
      (hermProjCLM ((Real.sqrt 1 : ℂ) • (σx * ρ + ρ * σxᴴ - (homodyneSignal σx ρ : ℂ) • ρ)))) =
      -3 * Real.log 2 :=
    (hasSum_antidiagonal_sigmaRepairedTerm zero_le_one σx hρ_pd hratio_eq.le).unique hsum_anti
  have hdiag_ge (m : ℕ) (hm4 : 4 ≤ m) : 1 ≤ |sigmaRepairedTerm 1 σx ρ (2 * m) (2 * m)| := by
    rw [sigmaRepairedTerm_diag_pauliX (by norm_num) (by norm_num) (by norm_num) (2 * m) (2 * m),
      show 2 * m + 2 * m = 4 * m by omega,
      show (-1 : ℝ) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul]; norm_num,
      show (1 / 3 - 2 / 3 : ℝ) / (1 / 3) = -1 by norm_num,
      show (-1 : ℝ) ^ (4 * m) = 1 by rw [show 4 * m = 2 * (2 * m) by omega, pow_mul]; norm_num,
      show (2 / 3 - 1 / 3 : ℝ) / (2 / 3) = 1 / 2 by norm_num,
      abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) * ((4 * m + 2 : ℕ) : ℝ)),
      abs_mul, abs_neg, abs_one, one_mul,
      abs_of_nonneg (by positivity :
        0 ≤ (1 / (1 / 3 : ℝ)) * 1 + (1 / (2 / 3 : ℝ)) * (1 / 2 : ℝ) ^ (4 * m))]
    have hbin : (((2 * m + 1 : ℕ) : ℝ) * ((4 * m + 2 : ℕ) : ℝ)) ≤
        ((4 * m).choose (2 * m) : ℝ) := by
      exact_mod_cast (diag_denom_le_two_pow_two_mul hm4).trans
        (by simpa [show 2 * (2 * m) = 4 * m by omega] using two_pow_le_central_binom (2 * m))
    have h1 : (1 : ℝ) ≤ ((4 * m).choose (2 * m) : ℝ) /
        (((2 * m + 1 : ℕ) : ℝ) * ((4 * m + 2 : ℕ) : ℝ)) := (one_le_div (by positivity)).mpr hbin
    have h2 : (1 : ℝ) ≤ (1 / (1 / 3 : ℝ)) * 1 + (1 / (2 / 3 : ℝ)) * (1 / 2 : ℝ) ^ (4 * m) := by
      have : 0 ≤ (1 / (2 / 3 : ℝ)) * (1 / 2 : ℝ) ^ (4 * m) := by positivity
      linarith
    nlinarith
  have hnot_prod : ¬ Summable (Function.uncurry (sigmaRepairedTerm 1 σx ρ)) := fun hs ↦
    not_summable_of_cofinite_abs_ge_one
      (Nat.cofinite_eq_atTop.symm ▸ Filter.frequently_atTop.mpr fun N ↦
        ⟨max N 4, le_max_left _ _, hdiag_ge _ (le_max_right _ _)⟩)
      (hs.comp_injective (i := fun m : ℕ ↦ (2 * m, 2 * m)) fun m n h ↦ by
        dsimp only at h; have := (Prod.ext_iff.mp h).1; omega)
  refine ⟨σx, ρ, hρ_pd, hρ_dm, hsig, hratio_eq, hsum_anti, hhess_eq, hnot_prod, ?_⟩
  rwa [show Function.uncurry (sigmaPrintedTerm 1 σx ρ) =
      Function.uncurry (sigmaRepairedTerm 1 σx ρ) from
    funext fun p ↦ (heq_term p.1 p.2).symm]

end Papers.arxiv_2407_06378

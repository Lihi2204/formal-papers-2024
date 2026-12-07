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
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2407_06378.PaychaFormula
public import Papers.arxiv_2407_06378.QubitProbe

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Analysis.SpecialFunctions.ArctanDeriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Section 4.1: Entropy Taylor Expansion, Fréchet Calculus, and Spohn's Formula

Formalization of Section 4.1 (`main.tex`, ll. 594–619) of John E. Gough and Nina H. Amini, *An
Exact Formula for Quantum Entropy Production along Quantum Trajectories* (`arXiv:2407.06378v2`):

- **Scalar & matrix Taylor expansion of $f(z) = -z \ln z$ (`main.tex`, ll. 595–599)**:
  `iteratedDeriv_negMulLog_zero`, `iteratedDeriv_negMulLog_one`, `iteratedDeriv_negMulLog_add_two`,
  `negMulLogTaylorCoeff`, radius lower bound, and matrix evaluation
  `holomorphicDeriv_negMulLogTaylorCoeff_eq_cfc` on positive-definite Hermitian states.
- **Fréchet $C^2$ calculus of von Neumann entropy on positive-definite states**:
  `vonNeumannEntropySA`, `posDefSA`, `hermProjCLM`, `vonNeumannEntropyHerm`, first and second
  Fréchet derivatives, `contDiffOn_vonNeumannEntropySA`, and `contDiffOn_vonNeumannEntropyHerm`.
- **Discrete first-order entropy update and Spohn's formula (`main.tex`, ll. 601–618)**:
  `exists_abs_vonNeumannEntropy_uncondStep_sub_le` for the qubit-probe step and
  `posDef_superopExp_gklsGenerator` / `hasDerivAt_vonNeumannEntropy_superopExp_gkls` for the
  GKLS quantum dynamical semigroup.
-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix MatrixOrder NNReal ENNReal Topology

namespace Papers.arxiv_2407_06378

/-! ### Higher Derivatives and Analytic Taylor Series of $f(z) = -z \ln z$ -/

section NegMulLogTaylor

/-- Zeroth derivative of $f(z) = -z \ln z$. -/
theorem iteratedDeriv_negMulLog_zero (z : ℝ) :
    iteratedDeriv 0 Real.negMulLog z = -z * Real.log z := by
  rw [iteratedDeriv_zero, Real.negMulLog_def]

/-- First derivative $f^{(1)}(z) = -(1 + \ln z)$ for $z \neq 0$. -/
theorem iteratedDeriv_negMulLog_one {z : ℝ} (hz : z ≠ 0) :
    iteratedDeriv 1 Real.negMulLog z = -(1 + Real.log z) := by
  rw [iteratedDeriv_one, Real.deriv_negMulLog hz]; ring

/-- Higher derivatives $f^{(m+2)}(z) = m!\,(-1/z)^{m+1}$ for $z \neq 0$ (`main.tex`, l. 598). -/
theorem iteratedDeriv_negMulLog_add_two {z : ℝ} (hz : z ≠ 0) (m : ℕ) :
    iteratedDeriv (m + 2) Real.negMulLog z = (m.factorial : ℝ) * (-z⁻¹) ^ (m + 1) := by
  have h2 : deriv^[2] Real.negMulLog = fun x : ℝ ↦ -x⁻¹ := funext Real.deriv2_negMulLog
  rw [iteratedDeriv_eq_iterate, Function.iterate_add_apply, h2,
    ← iteratedDeriv_eq_iterate, iteratedDeriv_fun_neg, iteratedDeriv_inv hz m]
  rw [neg_pow (z⁻¹) (m + 1), pow_succ (-1 : ℝ) m]; ring

/-- Scalar Taylor coefficients $c_n = f^{(n)}(z_0) / n!$ of $f(z) = -z \ln z$ at $z_0$. -/
def negMulLogTaylorCoeff (z₀ : ℝ) : ℕ → ℂ
  | 0 => (-z₀ * Real.log z₀ : ℝ)
  | 1 => (-(1 + Real.log z₀) : ℝ)
  | k + 2 =>
      ((-1 : ℂ) ^ (k + 1)) / (((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * (z₀ : ℂ) ^ (k + 1))

@[simp, grind =] theorem negMulLogTaylorCoeff_zero (z₀ : ℝ) :
    negMulLogTaylorCoeff z₀ 0 = (-z₀ * Real.log z₀ : ℝ) := by rfl

@[simp, grind =] theorem negMulLogTaylorCoeff_one (z₀ : ℝ) :
    negMulLogTaylorCoeff z₀ 1 = (-(1 + Real.log z₀) : ℝ) := by rfl

@[simp, grind =] theorem negMulLogTaylorCoeff_add_two (z₀ : ℝ) (k : ℕ) :
    negMulLogTaylorCoeff z₀ (k + 2) =
      ((-1 : ℂ) ^ (k + 1)) / (((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * (z₀ : ℂ) ^ (k + 1)) := by
  rfl

/-- Radius of convergence of `negMulLogTaylorCoeff z₀` is at least `z₀` whenever `0 < z₀`. -/
theorem le_radius_negMulLogTaylorCoeff {z₀ : ℝ} (hz₀ : 0 < z₀) :
    (Real.toNNReal z₀ : ℝ≥0∞) ≤
      (FormalMultilinearSeries.ofScalars ℂ (negMulLogTaylorCoeff z₀)).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have hr_lt : (r : ℝ) < z₀ := by
    rw [← Real.lt_toNNReal_iff_coe_lt]; exact ENNReal.coe_lt_coe.mp hr
  let C : ℝ :=
    max (|(-z₀ * Real.log z₀)|) (max (|-(1 + Real.log z₀)| * z₀) z₀)
  refine FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_norm_eq_mul,
    ContinuousMultilinearMap.norm_mkPiAlgebraFin, mul_one]
  rcases n with _ | _ | k
  · simp only [negMulLogTaylorCoeff_zero, pow_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact le_max_left _ _
  · simp only [zero_add, negMulLogTaylorCoeff_one, Complex.norm_real, Real.norm_eq_abs, pow_one]
    calc |-(1 + Real.log z₀)| * (r : ℝ)
        ≤ |-(1 + Real.log z₀)| * z₀ := mul_le_mul_of_nonneg_left hr_lt.le (abs_nonneg _)
      _ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  · simp only [negMulLogTaylorCoeff_add_two, norm_div, norm_pow, norm_neg, norm_one, one_pow,
      norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz₀]
    have hq : ((r : ℝ) / z₀) ^ (k + 1) ≤ 1 :=
      pow_le_one₀ (div_nonneg r.coe_nonneg hz₀.le) ((div_le_one hz₀).mpr hr_lt.le)
    have hden : (1 : ℝ) ≤ (k + 2 : ℕ) * (k + 1 : ℕ) := by
      exact_mod_cast Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    calc 1 / ((k + 2 : ℕ) * (k + 1 : ℕ) * z₀ ^ (k + 1)) * (r : ℝ) ^ (k + 2)
        = (r : ℝ) * (((r : ℝ) / z₀) ^ (k + 1)) / ((k + 2 : ℕ) * (k + 1 : ℕ)) := by
            rw [div_pow, pow_succ']; ring
      _ ≤ (r : ℝ) * 1 / 1 := div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hq r.coe_nonneg) zero_lt_one hden
      _ ≤ z₀ := by linarith
      _ ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)

private lemma descFactorial_le_pow (a b : ℕ) : a.descFactorial b ≤ a ^ b := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.descFactorial_succ, pow_succ']; exact Nat.mul_le_mul (Nat.sub_le a b) ih

private lemma choose_add_le_pow (K r : ℕ) : (K + r).choose r ≤ (K + r) ^ r :=
  ((Nat.le_mul_of_pos_left ((K + r).choose r) (Nat.factorial_pos r)).trans_eq
    (Nat.descFactorial_eq_factorial_mul_choose (K + r) r).symm).trans (descFactorial_le_pow _ r)

private lemma summable_choose_mul_pow {y : ℝ} (hy : |y| < 1) (r : ℕ) :
    Summable fun K : ℕ ↦ ‖((K + r).choose r : ℝ) * y ^ K‖ := by
  by_cases hy0 : y = 0
  · refine summable_of_ne_finset_zero (s := {0}) fun K hK ↦ ?_
    simp [hy0, Finset.notMem_singleton.mp hK]
  have habs : ‖|y|‖ < 1 := by simpa [Real.norm_eq_abs, abs_abs] using hy
  have hpow : Summable fun N : ℕ ↦ (N : ℝ) ^ r * |y| ^ N :=
    summable_pow_mul_geometric_of_norm_lt_one r habs
  have hshift : Summable fun K : ℕ ↦ ((K + r : ℕ) : ℝ) ^ r * |y| ^ (K + r) :=
    (summable_nat_add_iff r).mpr hpow
  have hscaled : Summable fun K : ℕ ↦ ((K + r : ℕ) : ℝ) ^ r * |y| ^ K := by
    refine (hshift.mul_left ((|y| ^ r)⁻¹)).congr fun K ↦ ?_
    have hyr : |y| ^ r ≠ 0 := pow_ne_zero r (abs_ne_zero.mpr hy0)
    rw [pow_add]; field_simp [hyr]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun K ↦ ?_) hscaled
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast choose_add_le_pow K r) (by positivity)

private lemma hasSum_choose_mul_pow {y : ℝ} (hy : |y| < 1) (r : ℕ) :
    HasSum (fun K : ℕ ↦ ((K + r).choose r : ℝ) * y ^ K) ((1 - y) ^ (-(r + 1 : ℤ))) := by
  induction r with
  | zero =>
    have hg := hasSum_geometric_of_abs_lt_one hy
    simpa [zpow_neg_one] using hg
  | succ r ih =>
    have h0 := hasSum_geometric_of_abs_lt_one hy
    have hmul : (∑' K : ℕ, ((K + r).choose r : ℝ) * y ^ K) * (∑' K : ℕ, y ^ K) =
        ∑' K : ℕ, ∑ ab ∈ Finset.antidiagonal K,
          (((ab.1 + r).choose r : ℝ) * y ^ ab.1) * (y ^ ab.2) :=
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_choose_mul_pow hy r)
        (by simpa using summable_choose_mul_pow hy 0)
    rw [ih.tsum_eq, h0.tsum_eq] at hmul
    have hne : 1 - y ≠ 0 := by linarith [(abs_lt.mp hy).2]
    have hlhs : (1 - y) ^ (-(r + 1 : ℤ)) * (1 - y)⁻¹ = (1 - y) ^ (-((r + 1 : ℕ) + 1 : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hne]; congr 1
    have hrhs (K : ℕ) : ∑ ab ∈ Finset.antidiagonal K,
          (((ab.1 + r).choose r : ℝ) * y ^ ab.1) * (y ^ ab.2) =
        ((K + (r + 1)).choose (r + 1) : ℝ) * y ^ K := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
        ((a + r).choose r : ℝ) * y ^ a * y ^ b)]
      have hterm : ∑ k ∈ Finset.range (K + 1),
            ((k + r).choose r : ℝ) * y ^ k * y ^ (K - k) =
          ∑ k ∈ Finset.range (K + 1), ((k + r).choose r : ℝ) * y ^ K := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hkK]
      rw [hterm, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_add_choose K r,
        show K + r + 1 = K + (r + 1) by omega]
    simp_rw [hrhs] at hmul
    rw [hlhs] at hmul
    have hsum := (summable_choose_mul_pow hy (r + 1)).of_norm.hasSum
    rwa [← hmul] at hsum

private lemma negMulLogTaylorCoeff_re_add_two (z₀ : ℝ) (k : ℕ) :
    (negMulLogTaylorCoeff z₀ (k + 2)).re =
      (-1 : ℝ) ^ (k + 1) / (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * z₀ ^ (k + 1)) := by
  have hc : negMulLogTaylorCoeff z₀ (k + 2) =
      (((-1 : ℝ) ^ (k + 1) /
        (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * z₀ ^ (k + 1)) : ℝ) : ℂ) := by
    rw [negMulLogTaylorCoeff_add_two]; push_cast; rfl
  rw [hc, Complex.ofReal_re]

private lemma negMulLogTaylorCoeff_im (z₀ : ℝ) (n : ℕ) :
    (negMulLogTaylorCoeff z₀ n).im = 0 := by
  rcases n with _ | _ | k
  · simp [negMulLogTaylorCoeff_zero]
  · simp [negMulLogTaylorCoeff_one]
  · have hc : negMulLogTaylorCoeff z₀ (k + 2) =
        (((-1 : ℝ) ^ (k + 1) /
          (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * z₀ ^ (k + 1)) : ℝ) : ℂ) := by
      rw [negMulLogTaylorCoeff_add_two]; push_cast; rfl
    rw [hc, Complex.ofReal_im]

private lemma hasSum_negMulLogTaylorCoeff_real (m : ℕ) {z₀ z : ℝ} (hz₀ : 0 < z₀)
    (hz : |z - z₀| < z₀) :
    HasSum (fun K : ℕ ↦
      (((K + m).descFactorial m : ℂ) * negMulLogTaylorCoeff z₀ (K + m)) *
        ((z - z₀ : ℝ) : ℂ) ^ K) ((iteratedDeriv m Real.negMulLog z : ℝ) : ℂ) := by
  have hz_pos : 0 < z := by linarith [(abs_lt.mp hz).1]
  let y : ℝ := -(z - z₀) / z₀
  have hy_abs : |y| < 1 := by
    rw [abs_div, abs_neg, abs_of_pos hz₀, div_lt_one hz₀]; exact hz
  have hy_1sub : 1 - y = z / z₀ := by dsimp [y]; field_simp [hz₀.ne']; ring
  have hreal : HasSum (fun K : ℕ ↦
      ((K + m).descFactorial m : ℝ) * (negMulLogTaylorCoeff z₀ (K + m)).re * (z - z₀) ^ K)
      (iteratedDeriv m Real.negMulLog z) := by
    rcases m with _ | _ | r
    · have hg := Real.hasSum_pow_div_log_of_abs_lt_one hy_abs
      have hg_shift : HasSum (fun k : ℕ ↦ y ^ (k + 2) / ((k + 2 : ℕ) : ℝ))
          (-Real.log (1 - y) - y) := by
        have hs := (hasSum_nat_add_iff' 1).mpr hg
        simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at hs
        refine hs.congr_fun fun k ↦ ?_; congr 1; push_cast; ring
      have hg_mul : HasSum (fun k : ℕ ↦ y ^ (k + 2) / ((k + 1 : ℕ) : ℝ))
          (-y * Real.log (1 - y)) := by
        simpa [pow_succ', mul_div_assoc, mul_neg] using hg.mul_left y
      have hdiff : HasSum (fun k : ℕ ↦ y ^ (k + 2) / (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)))
          ((1 - y) * Real.log (1 - y) + y) := by
        rw [show (1 - y) * Real.log (1 - y) + y =
            (-y * Real.log (1 - y)) - (-Real.log (1 - y) - y) by ring]
        refine (hg_mul.sub hg_shift).congr_fun fun k ↦ ?_
        have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
        have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hk1, hk2]; ring
      have htail : HasSum (fun k : ℕ ↦
          ((k + 2).descFactorial 0 : ℝ) * (negMulLogTaylorCoeff z₀ (k + 2)).re *
            (z - z₀) ^ (k + 2))
          (-z * Real.log (z / z₀) + (z - z₀)) := by
        have hrhs : -z * Real.log (z / z₀) + (z - z₀) =
            (-z₀) * ((1 - y) * Real.log (1 - y) + y) := by
          rw [hy_1sub]; dsimp [y]; field_simp [hz₀.ne']; ring
        rw [hrhs]
        refine (hdiff.mul_left (-z₀)).congr_fun fun k ↦ ?_
        rw [Nat.descFactorial_zero, Nat.cast_one, one_mul, negMulLogTaylorCoeff_re_add_two]
        have hyk : y ^ (k + 2) =
            (-1 : ℝ) ^ (k + 2) * (z - z₀) ^ (k + 2) / z₀ ^ (k + 2) := by
          dsimp [y]; rw [div_pow, neg_pow]
        rw [hyk, pow_succ' z₀ (k + 1), pow_succ (-1 : ℝ) (k + 1)]
        field_simp [hz₀.ne']
      have hsum_target : -z * Real.log (z / z₀) + (z - z₀) =
          iteratedDeriv 0 Real.negMulLog z -
            ((0 : ℕ).descFactorial 0 * (negMulLogTaylorCoeff z₀ 0).re * (z - z₀) ^ 0 +
              (1 : ℕ).descFactorial 0 * (negMulLogTaylorCoeff z₀ 1).re * (z - z₀) ^ 1) := by
        simp only [Nat.descFactorial_zero, Nat.cast_one, one_mul, pow_zero, pow_one, mul_one,
          negMulLogTaylorCoeff_zero, negMulLogTaylorCoeff_one, Complex.ofReal_re,
          iteratedDeriv_negMulLog_zero, Real.log_div hz_pos.ne' hz₀.ne']
        ring
      rw [hsum_target] at htail
      have htail' : HasSum (fun k ↦ ((k + 2 + 0).descFactorial 0 : ℝ) *
            (negMulLogTaylorCoeff z₀ (k + 2 + 0)).re * (z - z₀) ^ (k + 2))
          (iteratedDeriv 0 Real.negMulLog z -
            ∑ i ∈ Finset.range 2, ((i + 0).descFactorial 0 : ℝ) *
              (negMulLogTaylorCoeff z₀ (i + 0)).re * (z - z₀) ^ i) := by
        simpa [Finset.sum_range_succ, Finset.sum_range_one] using htail
      exact (hasSum_nat_add_iff' 2).mp htail'
    · have hg := Real.hasSum_pow_div_log_of_abs_lt_one hy_abs
      have htail : HasSum (fun k : ℕ ↦
          (((k + 1) + 1).descFactorial 1 : ℝ) * (negMulLogTaylorCoeff z₀ ((k + 1) + 1)).re *
            (z - z₀) ^ (k + 1)) (-Real.log (z / z₀)) := by
        rw [← hy_1sub]
        refine hg.congr_fun fun k ↦ ?_
        have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hyk : y ^ (k + 1) = (-1 : ℝ) ^ (k + 1) * (z - z₀) ^ (k + 1) / z₀ ^ (k + 1) := by
          dsimp [y]; rw [div_pow, neg_pow]
        rw [show (k + 1) + 1 = k + 2 by omega, Nat.descFactorial_one,
          negMulLogTaylorCoeff_re_add_two, hyk]
        push_cast; field_simp [hk2, hz₀.ne']
      have hsum_target : -Real.log (z / z₀) =
          iteratedDeriv 1 Real.negMulLog z -
            ((0 + 1 : ℕ).descFactorial 1 : ℝ) * (negMulLogTaylorCoeff z₀ (0 + 1)).re *
              (z - z₀) ^ 0 := by
        simp only [zero_add, Nat.descFactorial_one, Nat.cast_one, one_mul, pow_zero, mul_one,
          negMulLogTaylorCoeff_one, Complex.ofReal_re, iteratedDeriv_negMulLog_one hz_pos.ne',
          Real.log_div hz_pos.ne' hz₀.ne']
        ring
      rw [hsum_target] at htail
      exact (hasSum_nat_add_iff' 1).mp (by simpa [Finset.sum_range_one] using htail)
    · have hs := (hasSum_choose_mul_pow hy_abs r).mul_left ((r.factorial : ℝ) * (-z₀⁻¹) ^ (r + 1))
      rw [show (r.factorial : ℝ) * (-z₀⁻¹) ^ (r + 1) * (1 - y) ^ (-(r + 1 : ℤ)) =
          iteratedDeriv (r + 2) Real.negMulLog z by
        rw [hy_1sub, zpow_neg, show (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) by omega,
          zpow_natCast, div_pow, inv_div, ← div_pow, mul_assoc, ← mul_pow,
          show (-z₀⁻¹) * (z₀ / z) = -z⁻¹ by field_simp [hz₀.ne', hz_pos.ne'],
          iteratedDeriv_negMulLog_add_two hz_pos.ne' r]] at hs
      refine hs.congr_fun fun K ↦ ?_
      have hdesc : ((K + (r + 2)).descFactorial (r + 2) : ℝ) =
          ((K + r + 2 : ℕ) : ℝ) * ((K + r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) *
            ((K + r).choose r : ℝ) := by
        have h1 : (K + (r + 2)).descFactorial (r + 2) =
            (K + r + 2) * (K + r + 1) * (K + r).descFactorial r := by
          rw [show K + (r + 2) = (K + r + 1) + 1 by omega, Nat.succ_descFactorial_succ,
            show K + r + 1 = (K + r) + 1 by omega, Nat.succ_descFactorial_succ]; ring
        rw [h1, Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
      have hre : (negMulLogTaylorCoeff z₀ (K + (r + 2))).re =
          (-1 : ℝ) ^ (K + r + 1) /
            (((K + r + 2 : ℕ) : ℝ) * ((K + r + 1 : ℕ) : ℝ) * z₀ ^ (K + r + 1)) := by
        rw [show K + (r + 2) = (K + r) + 2 by omega, negMulLogTaylorCoeff_re_add_two, add_assoc]
      have hk2 : ((K + r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hk1 : ((K + r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hyk : y ^ K = (-1 : ℝ) ^ K * (z - z₀) ^ K / z₀ ^ K := by
        dsimp [y]; rw [div_pow, neg_pow]
      have hzpow : z₀ ^ (K + r + 1) = z₀ ^ K * z₀ ^ (r + 1) := by
        rw [← pow_add]; congr 1
      have hnpow : (-1 : ℝ) ^ (K + r + 1) = (-1 : ℝ) ^ K * (-1 : ℝ) ^ (r + 1) := by
        rw [← pow_add]; congr 1
      have hinvpow : (-z₀⁻¹) ^ (r + 1) = (-1 : ℝ) ^ (r + 1) / z₀ ^ (r + 1) := by
        rw [show -z₀⁻¹ = (-1 : ℝ) / z₀ by ring, div_pow]
      rw [hdesc, hre, hyk, hzpow, hnpow, hinvpow]
      field_simp [hk2, hk1, hz₀.ne']
  refine (hreal.map Complex.ofRealHom Complex.continuous_ofReal).congr_fun fun K ↦ ?_
  have hceq : negMulLogTaylorCoeff z₀ (K + m) = ((negMulLogTaylorCoeff z₀ (K + m)).re : ℂ) :=
    Complex.ext rfl (negMulLogTaylorCoeff_im z₀ (K + m))
  have hcoe : Complex.ofRealHom (((K + m).descFactorial m : ℝ) *
      (negMulLogTaylorCoeff z₀ (K + m)).re * (z - z₀) ^ K) =
      ((((K + m).descFactorial m : ℝ) *
        (negMulLogTaylorCoeff z₀ (K + m)).re * (z - z₀) ^ K : ℝ) : ℂ) := rfl
  dsimp only [Function.comp_def]; rw [hcoe]
  conv_lhs => rw [hceq]
  push_cast; ring

/-- Canonical spectral center `(λ_min(ρ) + λ_max(ρ)) / 2` (or `1` on empty index sets). -/
def spectralCenter {s : Type*} [Fintype s] [DecidableEq s] (ρ : Matrix s s ℂ) : ℝ :=
  by classical exact
    if _ : Nonempty s then
      if hρ : ρ.IsHermitian then (hρ.minEigenvalue + hρ.maxEigenvalue) / 2 else 1
    else 1

theorem spectralCenter_of_posDef {s : Type*} [Fintype s] [DecidableEq s] [Nonempty s]
    {ρ : Matrix s s ℂ} (hρ : ρ.PosDef) :
    spectralCenter ρ = (hρ.isHermitian.minEigenvalue + hρ.isHermitian.maxEigenvalue) / 2 := by
  classical
  unfold spectralCenter
  simp [‹Nonempty s›, hρ.isHermitian]

theorem spectralCenter_pos_of_posDef {s : Type*} [Fintype s] [DecidableEq s]
    {ρ : Matrix s s ℂ} (hρ : ρ.PosDef) : 0 < spectralCenter ρ := by
  classical
  by_cases hs : Nonempty s
  · rw [spectralCenter_of_posDef hρ]
    have hmin := (hρ.isHermitian.posDef_iff_minEigenvalue_pos).mp hρ
    have hle := hρ.isHermitian.minEigenvalue_le_maxEigenvalue
    linarith
  · unfold spectralCenter; simp [hs]

theorem abs_eigenvalue_sub_spectralCenter_lt {s : Type*} [Fintype s] [DecidableEq s]
    {ρ : Matrix s s ℂ} (hρ : ρ.PosDef) (i : s) :
    |hρ.isHermitian.eigenvalues i - spectralCenter ρ| < spectralCenter ρ := by
  have : Nonempty s := ⟨i⟩
  rw [spectralCenter_of_posDef hρ]
  have hmin : 0 < hρ.isHermitian.minEigenvalue :=
    (hρ.isHermitian.posDef_iff_minEigenvalue_pos).mp hρ
  have hlo : hρ.isHermitian.minEigenvalue ≤ hρ.isHermitian.eigenvalues i :=
    hρ.isHermitian.minEigenvalue_le_eigenvalues i
  have hhi : hρ.isHermitian.eigenvalues i ≤ hρ.isHermitian.maxEigenvalue :=
    hρ.isHermitian.eigenvalues_le_maxEigenvalue i
  rw [abs_lt]; constructor <;> linarith

private lemma unitary_conj_diagonal_sub_smul {s : Type*} [Fintype s] [DecidableEq s]
    {U : Matrix s s ℂ} (hU1 : U * Uᴴ = 1) (v : s → ℂ) (c : ℂ) :
    U * Matrix.diagonal v * Uᴴ - c • 1 = U * Matrix.diagonal (fun i ↦ v i - c) * Uᴴ := by
  have hc : c • (1 : Matrix s s ℂ) = U * Matrix.diagonal (fun _ ↦ c) * Uᴴ := by
    have hdiag : Matrix.diagonal (fun _ : s ↦ c) = c • (1 : Matrix s s ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_smul, Matrix.mul_one, smul_mul_assoc, hU1]
  rw [hc, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact congrArg (fun D ↦ U * D * Uᴴ) (Matrix.ext fun i j ↦ by
    by_cases hij : i = j <;> simp [hij])

private lemma unitary_conj_diagonal_pow {s : Type*} [Fintype s] [DecidableEq s]
    {U : Matrix s s ℂ} (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) (v : s → ℂ) (k : ℕ) :
    (U * Matrix.diagonal v * Uᴴ) ^ k = U * Matrix.diagonal (fun i ↦ v i ^ k) * Uᴴ := by
  induction k with
  | zero => simp [hU1]
  | succ k ih =>
    rw [pow_succ, ih]
    calc U * Matrix.diagonal (fun i ↦ v i ^ k) * Uᴴ * (U * Matrix.diagonal v * Uᴴ)
        = U * (Matrix.diagonal (fun i ↦ v i ^ k) * (Uᴴ * U) * Matrix.diagonal v) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ v i ^ (k + 1)) * Uᴴ := by
          rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          exact congrArg (fun M ↦ U * M * Uᴴ)
            (congrArg Matrix.diagonal (funext fun i ↦ (pow_succ _ k).symm))

open scoped Matrix.Norms.L2Operator in
theorem l2_opNorm_sub_spectralCenter_lt {s : Type*} [Fintype s] [DecidableEq s]
    {ρ : Matrix s s ℂ} (hρ : ρ.PosDef) :
    ‖ρ - (spectralCenter ρ : ℂ) • 1‖ < spectralCenter ρ := by
  by_cases hs : Nonempty s
  · set hH := hρ.isHermitian
    set U : Matrix s s ℂ := ↑hH.eigenvectorUnitary
    have hU : U ∈ unitary (Matrix s s ℂ) := hH.eigenvectorUnitary.2
    have hspec : ρ = U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hH.spectral_theorem
    have hU1 : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hdiff : ρ - (spectralCenter ρ : ℂ) • 1 =
        U * Matrix.diagonal (fun i ↦ ((hH.eigenvalues i - spectralCenter ρ : ℝ) : ℂ)) * Uᴴ := by
      nth_rw 1 [hspec]
      rw [unitary_conj_diagonal_sub_smul hU1]
      exact congrArg (fun D ↦ U * D * Uᴴ)
        (congrArg Matrix.diagonal (funext fun i ↦ by push_cast; rfl))
    let M : ℝ := (hH.maxEigenvalue - hH.minEigenvalue) / 2
    have hmin : 0 < hH.minEigenvalue := (hH.posDef_iff_minEigenvalue_pos).mp hρ
    have hM_nn : 0 ≤ M := by
      dsimp [M]; linarith [hH.minEigenvalue_le_maxEigenvalue]
    have hM_lt : M < spectralCenter ρ := by
      rw [spectralCenter_of_posDef hρ]; dsimp [M]; linarith
    rw [hdiff, CStarRing.norm_mul_mem_unitary _
        ((Matrix.star_eq_conjTranspose U) ▸ Unitary.star_mem hU),
      CStarRing.norm_mem_unitary_mul _ hU, Matrix.l2_opNorm_diagonal]
    refine ((pi_norm_le_iff_of_nonneg hM_nn).mpr fun i ↦ ?_).trans_lt hM_lt
    rw [Complex.norm_real, Real.norm_eq_abs, spectralCenter_of_posDef hρ]
    have hlo := hH.minEigenvalue_le_eigenvalues i
    have hhi := hH.eigenvalues_le_maxEigenvalue i
    rw [abs_le]; constructor <;> dsimp [M] <;> linarith
  · have hz : ρ - (spectralCenter ρ : ℂ) • 1 = 0 := Matrix.ext fun i _ ↦ False.elim (hs ⟨i⟩)
    rw [hz, norm_zero]
    exact spectralCenter_pos_of_posDef hρ

private def diagConjCLM {s : Type*} [Fintype s] [DecidableEq s] (U : Matrix s s ℂ) :
    (s → ℂ) →L[ℂ] Matrix s s ℂ where
  toFun v := U * Matrix.diagonal v * Uᴴ
  map_add' u v := by
    have hd : Matrix.diagonal (u + v) = Matrix.diagonal u + Matrix.diagonal v := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hd, Matrix.mul_add, Matrix.add_mul]
  map_smul' c v := by simp [Matrix.diagonal_smul]
  cont := by
    refine (continuous_const.matrix_mul ?_).matrix_mul continuous_const
    refine continuous_matrix fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [continuous_apply]
    · simp [hij, continuous_const]

/-- For Hermitian `ρ` and any `z₀ > 0` with `∀ i, |λ_i(ρ) - z₀| < z₀`, the matrix power series
`holomorphicDeriv m (negMulLogTaylorCoeff z₀) z₀ ρ` equals
`cfc (iteratedDeriv m Real.negMulLog) ρ`. -/
theorem holomorphicDeriv_negMulLogTaylorCoeff_eq_cfc {s : Type*} [Fintype s] [DecidableEq s]
    (m : ℕ) {ρ : Matrix s s ℂ} (hρ : ρ.IsHermitian) {z₀ : ℝ} (hz₀ : 0 < z₀)
    (hspec : ∀ i : s, |hρ.eigenvalues i - z₀| < z₀) :
    holomorphicDeriv m (negMulLogTaylorCoeff z₀) (z₀ : ℂ) ρ =
      cfc (iteratedDeriv m Real.negMulLog) ρ := by
  set U : Matrix s s ℂ := ↑hρ.eigenvectorUnitary
  have hU1 : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hρ.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hρ.eigenvectorUnitary
  have hbase : ρ - (z₀ : ℂ) • 1 =
      U * Matrix.diagonal (fun i ↦ ((hρ.eigenvalues i - z₀ : ℝ) : ℂ)) * Uᴴ := by
    have hsp : ρ = U * Matrix.diagonal (fun i ↦ (hρ.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hρ.spectral_theorem
    nth_rw 1 [hsp]
    rw [unitary_conj_diagonal_sub_smul hU1]
    exact congrArg (fun D ↦ U * D * Uᴴ)
      (congrArg Matrix.diagonal (funext fun i ↦ by push_cast; rfl))
  have hpow (K : ℕ) : (ρ - (z₀ : ℂ) • 1) ^ K =
      U * Matrix.diagonal (fun i ↦ ((hρ.eigenvalues i - z₀ : ℝ) : ℂ) ^ K) * Uᴴ := by
    rw [hbase]; exact unitary_conj_diagonal_pow hU1 hU2 _ K
  have hvec : HasSum (fun (K : ℕ) (i : s) ↦ (((K + m).descFactorial m : ℂ) *
        negMulLogTaylorCoeff z₀ (K + m)) * ((hρ.eigenvalues i - z₀ : ℝ) : ℂ) ^ K)
      (fun i : s ↦ ((iteratedDeriv m Real.negMulLog (hρ.eigenvalues i) : ℝ) : ℂ)) :=
    Pi.hasSum.mpr fun i ↦ hasSum_negMulLogTaylorCoeff_real m hz₀ (hspec i)
  have hmat := hvec.map (diagConjCLM U) (diagConjCLM U).continuous
  have heq : (fun K : ℕ ↦ diagConjCLM U (fun i ↦ (((K + m).descFactorial m : ℂ) *
        negMulLogTaylorCoeff z₀ (K + m)) * ((hρ.eigenvalues i - z₀ : ℝ) : ℂ) ^ K)) =
      fun K : ℕ ↦ (((K + m).descFactorial m : ℂ) * negMulLogTaylorCoeff z₀ (K + m)) •
        (ρ - (z₀ : ℂ) • 1) ^ K := by
    ext K i j
    have h1 := (diagConjCLM U).map_smul
      (((K + m).descFactorial m : ℂ) * negMulLogTaylorCoeff z₀ (K + m))
      (fun i ↦ ((hρ.eigenvalues i - z₀ : ℝ) : ℂ) ^ K)
    have h2 : diagConjCLM U (fun i ↦ ((hρ.eigenvalues i - z₀ : ℝ) : ℂ) ^ K) =
        (ρ - (z₀ : ℂ) • 1) ^ K := (hpow K).symm
    exact congrArg (fun M : Matrix s s ℂ ↦ M i j) (h1.trans (congrArg _ h2))
  have hsum_eq : (∑' K : ℕ, diagConjCLM U (fun i ↦ (((K + m).descFactorial m : ℂ) *
        negMulLogTaylorCoeff z₀ (K + m)) * ((hρ.eigenvalues i - z₀ : ℝ) : ℂ) ^ K)) =
      holomorphicDeriv m (negMulLogTaylorCoeff z₀) (z₀ : ℂ) ρ := by
    rw [holomorphicDeriv_def]; exact congrArg tsum heq
  have htsum := hmat.tsum_eq
  dsimp only [Function.comp_def] at htsum
  rw [← hsum_eq, htsum]
  have hcfc : cfc (iteratedDeriv m Real.negMulLog) ρ =
      diagConjCLM U (fun i ↦ ((iteratedDeriv m Real.negMulLog (hρ.eigenvalues i) : ℝ) : ℂ)) := by
    simpa [diagConjCLM, U, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose, Function.comp_def] using
      hρ.cfc_eq (iteratedDeriv m Real.negMulLog)
  exact hcfc.symm

/-- For positive-definite `ρ` and any `z₀ > 0` with `∀ i, |λ_i(ρ) - z₀| < z₀`,
`holomorphicFun (negMulLogTaylorCoeff z₀) z₀ ρ = cfc Real.negMulLog ρ`. -/
theorem holomorphicFun_negMulLogTaylorCoeff_eq_cfc {s : Type*} [Fintype s] [DecidableEq s]
    {ρ : Matrix s s ℂ} (hρ : ρ.IsHermitian) {z₀ : ℝ} (hz₀ : 0 < z₀)
    (hspec : ∀ i : s, |hρ.eigenvalues i - z₀| < z₀) :
    holomorphicFun (negMulLogTaylorCoeff z₀) (z₀ : ℂ) ρ = cfc Real.negMulLog ρ := by
  simpa [holomorphicFun_eq_holomorphicDeriv_zero, iteratedDeriv_zero] using
    holomorphicDeriv_negMulLogTaylorCoeff_eq_cfc 0 hρ hz₀ hspec

/-- First derivative evaluation for `negMulLogTaylorCoeff`:
`holomorphicDeriv 1 (negMulLogTaylorCoeff z₀) z₀ ρ = -(1 + cfc Real.log ρ)`. -/
theorem holomorphicDeriv_one_negMulLogTaylorCoeff_eq {s : Type*} [Fintype s] [DecidableEq s]
    {ρ : Matrix s s ℂ} (hρ : ρ.PosDef) {z₀ : ℝ} (hz₀ : 0 < z₀)
    (hspec : ∀ i : s, |hρ.isHermitian.eigenvalues i - z₀| < z₀) :
    holomorphicDeriv 1 (negMulLogTaylorCoeff z₀) (z₀ : ℂ) ρ = -(1 + cfc Real.log ρ) := by
  rw [holomorphicDeriv_negMulLogTaylorCoeff_eq_cfc 1 hρ.isHermitian hz₀ hspec]
  have hcongr : cfc (iteratedDeriv 1 Real.negMulLog) ρ =
      cfc (fun z : ℝ ↦ -(1 + Real.log z)) ρ :=
    cfc_congr fun x hx ↦ by
      obtain ⟨i, rfl⟩ := hρ.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hx
      exact iteratedDeriv_negMulLog_one (hρ.eigenvalues_pos i).ne'
  rw [hcongr, cfc_neg, cfc_add ρ (fun _ : ℝ ↦ (1 : ℝ)) Real.log
    ((ρ.finite_real_spectrum).continuousOn _) ((ρ.finite_real_spectrum).continuousOn _),
    cfc_const (1 : ℝ) ρ hρ.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, one_smul]

/-- Higher derivative evaluation for `negMulLogTaylorCoeff`:
`holomorphicDeriv (k + 2) (negMulLogTaylorCoeff z₀) z₀ ρ = k! • (-ρ⁻¹) ^ (k + 1)`. -/
theorem holomorphicDeriv_add_two_negMulLogTaylorCoeff_eq {s : Type*} [Fintype s] [DecidableEq s]
    (k : ℕ) {ρ : Matrix s s ℂ} (hρ : ρ.PosDef) {z₀ : ℝ} (hz₀ : 0 < z₀)
    (hspec : ∀ i : s, |hρ.isHermitian.eigenvalues i - z₀| < z₀) :
    holomorphicDeriv (k + 2) (negMulLogTaylorCoeff z₀) (z₀ : ℂ) ρ =
      (k.factorial : ℂ) • ((-ρ⁻¹) ^ (k + 1)) := by
  rw [holomorphicDeriv_negMulLogTaylorCoeff_eq_cfc (k + 2) hρ.isHermitian hz₀ hspec]
  set U : Matrix s s ℂ := ↑hρ.isHermitian.eigenvectorUnitary
  have hU1 : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hρ.isHermitian.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
  have hsp : ρ = U * Matrix.diagonal (fun i ↦ (hρ.isHermitian.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using hρ.isHermitian.spectral_theorem
  have hinv_r : ρ * (U * Matrix.diagonal (fun i ↦ ((hρ.isHermitian.eigenvalues i : ℂ)⁻¹)) * Uᴴ) =
      1 := by
    conv_lhs => arg 1; rw [hsp]
    calc U * Matrix.diagonal (fun i ↦ (hρ.isHermitian.eigenvalues i : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i ↦ ((hρ.isHermitian.eigenvalues i : ℂ)⁻¹)) * Uᴴ)
        = U * (Matrix.diagonal (fun i ↦ (hρ.isHermitian.eigenvalues i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i ↦ ((hρ.isHermitian.eigenvalues i : ℂ)⁻¹))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun _ ↦ (1 : ℂ)) * Uᴴ := by
          rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          exact congrArg (fun M ↦ U * M * Uᴴ) (congrArg Matrix.diagonal (funext fun i ↦
            mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hρ.eigenvalues_pos i).ne')))
      _ = 1 := by rw [Matrix.diagonal_one, Matrix.mul_one, hU1]
  have hinv : ρ⁻¹ = U * Matrix.diagonal (fun i ↦ ((hρ.isHermitian.eigenvalues i : ℂ)⁻¹)) * Uᴴ :=
    Matrix.inv_eq_right_inv hinv_r
  have hpow : (-ρ⁻¹) ^ (k + 1) =
      U * Matrix.diagonal (fun i ↦ (-(hρ.isHermitian.eigenvalues i : ℂ)⁻¹) ^ (k + 1)) * Uᴴ := by
    rw [hinv, show -(U * Matrix.diagonal (fun i ↦ ((hρ.isHermitian.eigenvalues i : ℂ)⁻¹)) * Uᴴ) =
        U * Matrix.diagonal (fun i ↦ -(hρ.isHermitian.eigenvalues i : ℂ)⁻¹) * Uᴴ by
      rw [← Matrix.neg_mul, ← Matrix.mul_neg, Matrix.diagonal_neg]]
    exact unitary_conj_diagonal_pow hU1 hU2 _ (k + 1)
  rw [hpow, hρ.isHermitian.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Function.comp_def]
  change U * Matrix.diagonal _ * Uᴴ =
    (k.factorial : ℂ) • (U * Matrix.diagonal _ * Uᴴ)
  rw [← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]
  refine congrArg (fun M ↦ U * M * Uᴴ) (congrArg Matrix.diagonal (funext fun i ↦ ?_))
  simp only [Pi.smul_apply, smul_eq_mul,
    iteratedDeriv_negMulLog_add_two (hρ.eigenvalues_pos i).ne' k]
  push_cast; rfl

end NegMulLogTaylor

/-! ### Fréchet $C^2$ Calculus of von Neumann Entropy on Positive-Definite States -/

section EntropyFrechetCalculus

open Polynomial
open scoped Matrix.Norms.L2Operator

/-- Real-linear orthogonal projection $M \mapsto \frac{1}{2}(M + M^\ast)$ onto `selfAdjoint`. -/
def hermProjCLM {s : Type*} [Fintype s] :
    Matrix s s ℂ →L[ℝ] selfAdjoint (Matrix s s ℂ) where
  toFun M := ⟨((1 / 2 : ℝ) : ℂ) • (M + Mᴴ), by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      RCLike.star_def, Complex.conj_ofReal, add_comm]⟩
  map_add' M N := Subtype.ext <| by
    simp only [AddSubgroup.coe_add, Matrix.conjTranspose_add, smul_add]; abel
  map_smul' r M := Subtype.ext <| by
    change (((1 / 2 : ℝ) : ℂ) • (r • M + (r • M)ᴴ)) = r • (((1 / 2 : ℝ) : ℂ) • (M + Mᴴ))
    rw [Matrix.conjTranspose_smul, star_trivial, ← smul_add, smul_comm]
  cont := Continuous.subtype_mk
    ((continuous_const (y := ((1 / 2 : ℝ) : ℂ))).smul
      (continuous_id.add (continuous_matrix fun i j ↦
        continuous_star.comp (continuous_apply_apply j i)))) _

@[simp, grind =] theorem hermProjCLM_apply_coe {s : Type*} [Fintype s] (M : Matrix s s ℂ) :
    (hermProjCLM M : Matrix s s ℂ) = ((1 / 2 : ℝ) : ℂ) • (M + Mᴴ) := by
  simp [hermProjCLM]

theorem hermProjCLM_of_isHermitian {s : Type*} [Fintype s] {M : Matrix s s ℂ}
    (hM : M.IsHermitian) : (hermProjCLM M : Matrix s s ℂ) = M := by
  rw [hermProjCLM_apply_coe, hM.eq, ← two_smul ℂ M, smul_smul]; norm_num

/-- Open cone of positive-definite self-adjoint matrices. -/
def posDefSA {s : Type*} : Set (selfAdjoint (Matrix s s ℂ)) :=
  {A | (A : Matrix s s ℂ).PosDef}

@[simp, grind =] theorem mem_posDefSA {s : Type*}
    (A : selfAdjoint (Matrix s s ℂ)) : A ∈ posDefSA ↔ (A : Matrix s s ℂ).PosDef := by rfl

theorem isOpen_posDefSA {s : Type*} [Finite s] :
    IsOpen (posDefSA (s := s)) := by
  classical
  let : Fintype s := Fintype.ofFinite s
  by_cases hs : Nonempty s
  · rw [Metric.isOpen_iff]
    intro A hA
    set hH : (A : Matrix s s ℂ).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2
    have hmin : 0 < hH.minEigenvalue := (hH.posDef_iff_minEigenvalue_pos).mp hA
    refine ⟨(1 / 2 : ℝ) * hH.minEigenvalue, by positivity, fun B hB ↦ ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, norm_sub_rev] at hB
    have hB_herm : (B : Matrix s s ℂ).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr B.2
    exact Matrix.PosDef.posDef_of_l2_opNorm_sub_le hA hB_herm (b := 1 / 2) (by norm_num) hB.le
  · have huniv : posDefSA (s := s) = Set.univ := by
      ext A; simp only [mem_posDefSA, Set.mem_univ, iff_true]
      exact ⟨Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2, fun x hx ↦
        (hx (Finsupp.ext fun i ↦ False.elim (hs ⟨i⟩))).elim⟩
    rw [huniv]; exact isOpen_univ

/-- Open neighborhood `{M | (hermProjCLM M).1.PosDef}` in `Matrix s s ℂ`. -/
def posDefHermSet {s : Type*} [Fintype s] : Set (Matrix s s ℂ) :=
  hermProjCLM ⁻¹' posDefSA

theorem isOpen_posDefHermSet {s : Type*} [Fintype s] :
    IsOpen (posDefHermSet (s := s)) :=
  isOpen_posDefSA.preimage hermProjCLM.continuous

theorem mem_posDefHermSet_of_posDef {s : Type*} [Fintype s] {M : Matrix s s ℂ}
    (hM : M.PosDef) : M ∈ posDefHermSet := by
  change (hermProjCLM M : Matrix s s ℂ).PosDef
  rwa [hermProjCLM_of_isHermitian hM.isHermitian]

/-- Von Neumann entropy $\mathsf{S}(A) = \mathrm{Re}\,\mathrm{tr}(f(A))$ on `selfAdjoint`. -/
def vonNeumannEntropySA {s : Type*} [Fintype s] [DecidableEq s]
    (A : selfAdjoint (Matrix s s ℂ)) : ℝ :=
  RCLike.re (Matrix.traceSpectralFun Real.negMulLog A)

theorem vonNeumannEntropySA_eq {s : Type*} [Fintype s] [DecidableEq s]
    (A : selfAdjoint (Matrix s s ℂ)) :
    vonNeumannEntropySA A = (A : Matrix s s ℂ).vonNeumannEntropy := by
  simp [vonNeumannEntropySA, Matrix.traceSpectralFun_def, Matrix.vonNeumannEntropy_def]

/-- Hermitian-projected von Neumann entropy $\mathsf{S}(\frac{1}{2}(M + M^\ast))$ on `Matrix`. -/
def vonNeumannEntropyHerm {s : Type*} [Fintype s] [DecidableEq s] (M : Matrix s s ℂ) : ℝ :=
  vonNeumannEntropySA (hermProjCLM M)

theorem vonNeumannEntropyHerm_of_isHermitian {s : Type*} [Fintype s] [DecidableEq s]
    {M : Matrix s s ℂ} (hM : M.IsHermitian) : vonNeumannEntropyHerm M = M.vonNeumannEntropy := by
  rw [vonNeumannEntropyHerm, vonNeumannEntropySA_eq, hermProjCLM_of_isHermitian hM]

/-- First Fréchet derivative CLM of `vonNeumannEntropySA` on `posDefSA`. -/
def vonNeumannEntropyGradCLM {s : Type*} [Fintype s] [DecidableEq s]
    (A : selfAdjoint (Matrix s s ℂ)) : selfAdjoint (Matrix s s ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp (Matrix.traceSpectralGradCLM Real.negMulLog A)

@[simp, grind =] theorem vonNeumannEntropyGradCLM_apply {s : Type*} [Fintype s] [DecidableEq s]
    (A H : selfAdjoint (Matrix s s ℂ)) :
    vonNeumannEntropyGradCLM A H =
      RCLike.re (cfc (deriv Real.negMulLog) (A : Matrix s s ℂ) * (H : Matrix s s ℂ)).trace := by
  simp [vonNeumannEntropyGradCLM]

/-- Second Fréchet derivative bilinear CLM of `vonNeumannEntropySA` on `posDefSA`. -/
def vonNeumannEntropyHessCLM {s : Type*} [Fintype s] [DecidableEq s]
    (A : selfAdjoint (Matrix s s ℂ)) :
    selfAdjoint (Matrix s s ℂ) →L[ℝ] (selfAdjoint (Matrix s s ℂ) →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ (selfAdjoint (Matrix s s ℂ)) ℂ ℝ Complex.reCLM).comp
    (Matrix.traceSpectralHessianCLM Real.negMulLog A)

@[simp, grind =] theorem vonNeumannEntropyHessCLM_apply {s : Type*} [Fintype s] [DecidableEq s]
    (A G H : selfAdjoint (Matrix s s ℂ)) :
    vonNeumannEntropyHessCLM A G H =
      RCLike.re (Matrix.traceSpectralHessianCLM Real.negMulLog A G H) := by
  simp [vonNeumannEntropyHessCLM]

theorem contDiffOn_negMulLog_Ioi (n : WithTop ℕ∞) :
    ContDiffOn ℝ n Real.negMulLog (Set.Ioi 0) := by
  have hlog : ContDiffOn ℝ n Real.log (Set.Ioi 0) :=
    Real.contDiffOn_log.mono fun _ hx h0 ↦ hx.ne' h0
  have heq : Set.EqOn Real.negMulLog (fun x ↦ -x * Real.log x) (Set.Ioi 0) := fun x _ ↦
    congrFun Real.negMulLog_def x
  exact (contDiffOn_id.neg.mul hlog).congr heq

private lemma spectrum_subset_Ioi_of_posDef {s : Type*} [Fintype s] [DecidableEq s]
    {A : Matrix s s ℂ} (hA : A.PosDef) : spectrum ℝ A ⊆ Set.Ioi (0 : ℝ) := by
  intro x hx
  obtain ⟨i, rfl⟩ := hA.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hx
  exact hA.eigenvalues_pos i

theorem hasFDerivAt_vonNeumannEntropySA {s : Type*} [Fintype s] [DecidableEq s]
    {A : selfAdjoint (Matrix s s ℂ)} (hA : A ∈ posDefSA) :
    HasFDerivAt vonNeumannEntropySA (vonNeumannEntropyGradCLM A) A :=
  Complex.reCLM.hasFDerivAt.comp A <|
    Matrix.hasFDerivAt_traceSpectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0)
      ((contDiffOn_negMulLog_Ioi 1).mono (Set.Subset.refl _))
      (spectrum_subset_Ioi_of_posDef hA)

theorem hasFDerivAt_vonNeumannEntropyGradCLM {s : Type*} [Fintype s] [DecidableEq s]
    {A : selfAdjoint (Matrix s s ℂ)} (hA : A ∈ posDefSA) :
    HasFDerivAt vonNeumannEntropyGradCLM (vonNeumannEntropyHessCLM A) A :=
  (ContinuousLinearMap.compL ℝ (selfAdjoint (Matrix s s ℂ)) ℂ ℝ
    Complex.reCLM).hasFDerivAt.comp A <|
      Matrix.hasFDerivAt_traceSpectralGradCLM_of_contDiffOn isOpen_Ioi (convex_Ioi 0)
        ((contDiffOn_negMulLog_Ioi 2).mono (Set.Subset.refl _))
        (spectrum_subset_Ioi_of_posDef hA)

private lemma cfc_poly_eval_eq_sum {s : Type*} [Fintype s] [DecidableEq s] (q : ℝ[X])
    {A : Matrix s s ℂ} (hA : A.IsHermitian) :
    cfc (fun x : ℝ ↦ q.eval x) A = ∑ k ∈ q.support, (q.coeff k : ℂ) • A ^ k := by
  set U : Matrix s s ℂ := ↑hA.eigenvectorUnitary
  have hU1 : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU2 : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hpow (k : ℕ) : A ^ k = U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ) ^ k) * Uᴴ := by
    have hsp : A = U * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hA.spectral_theorem
    conv_lhs => rw [hsp]
    exact unitary_conj_diagonal_pow hU1 hU2 _ k
  rw [hA.cfc_eq]
  simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Function.comp_def]
  change U * Matrix.diagonal (fun i ↦ ((q.eval (hA.eigenvalues i) : ℝ) : ℂ)) * Uᴴ = _
  have hdiag : Matrix.diagonal (fun i ↦ ((q.eval (hA.eigenvalues i) : ℝ) : ℂ)) =
      ∑ k ∈ q.support, (q.coeff k : ℂ) •
        Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ) ^ k) := by
    ext a b; by_cases hab : a = b
    · subst hab
      simp [Polynomial.eval_eq_sum, Polynomial.sum_def, Matrix.sum_apply, Complex.real_smul]
    · simp [hab, Matrix.sum_apply]
  rw [hdiag, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hpow k]

private lemma traceSpectralGradCLM_poly_contDiff {s : Type*} [Fintype s] [DecidableEq s]
    (p : ℝ[X]) : ContDiff ℝ 1 (Matrix.traceSpectralGradCLM (fun x ↦ p.eval x) :
      selfAdjoint (Matrix s s ℂ) → selfAdjoint (Matrix s s ℂ) →L[ℝ] ℂ) := by
  let : NormedAlgebra ℝ (Matrix s s ℂ) := Matrix.l2OpNormedAlgebraReal
  let traceMulLeftCLM : Matrix s s ℂ →L[ℝ] (selfAdjoint (Matrix s s ℂ) →L[ℝ] ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun M ↦
          { toFun := fun H ↦ (M * (H : Matrix s s ℂ)).trace
            map_add' := fun _ _ ↦ by simp [mul_add]
            map_smul' := fun r H ↦ by
              change (M * (r • (H : Matrix s s ℂ))).trace = _; simp [RCLike.real_smul_eq_coe_mul]
            cont := ((LinearMap.toContinuousLinearMap (Matrix.traceLinearMap s ℂ ℂ)).restrictScalars
              ℝ).continuous.comp (continuous_const.matrix_mul continuous_subtype_val) }
        map_add' := fun M₁ M₂ ↦ ContinuousLinearMap.ext fun H ↦ by
          change ((M₁ + M₂) * (H : Matrix s s ℂ)).trace = _ + _; simp [add_mul]
        map_smul' := fun r M ↦ ContinuousLinearMap.ext fun H ↦ by
          change ((r • M) * (H : Matrix s s ℂ)).trace = r • _; simp [RCLike.real_smul_eq_coe_mul] }
      (Fintype.card s : ℝ) fun M ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun H ↦ by
        change ‖(M * (H : Matrix s s ℂ)).trace‖ ≤ (Fintype.card s : ℝ) * ‖M‖ * ‖H‖
        exact (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans <| by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (norm_mul_le M (H : Matrix s s ℂ))
            (by positivity)
  let F : selfAdjoint (Matrix s s ℂ) → Matrix s s ℂ := fun A ↦
    ∑ k ∈ p.derivative.support, (p.derivative.coeff k : ℂ) • (A : Matrix s s ℂ) ^ k
  have hF_eq (A : selfAdjoint (Matrix s s ℂ)) :
      Matrix.traceSpectralGradCLM (fun x ↦ p.eval x) A = traceMulLeftCLM (F A) := by
    refine ContinuousLinearMap.ext fun H ↦ ?_
    rw [Matrix.traceSpectralGradCLM_apply]
    have hd : deriv (fun x ↦ p.eval x) = fun x ↦ p.derivative.eval x := by
      ext x; exact p.deriv
    rw [hd, cfc_poly_eval_eq_sum p.derivative (Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2)]
    rfl
  rw [show (Matrix.traceSpectralGradCLM (fun x ↦ p.eval x) :
      selfAdjoint (Matrix s s ℂ) → selfAdjoint (Matrix s s ℂ) →L[ℝ] ℂ) =
      fun A ↦ traceMulLeftCLM (F A) from funext hF_eq]
  refine traceMulLeftCLM.contDiff.comp (ContDiff.sum fun k _ ↦ ?_)
  exact (((selfAdjoint.submodule ℝ (Matrix s s ℂ)).subtypeL.contDiff).pow k).const_smul
    (p.derivative.coeff k : ℂ)

private lemma polynomial_contDiff {n : WithTop ℕ∞} (p : ℝ[X]) :
    ContDiff ℝ n (fun x : ℝ ↦ p.eval x) := by
  have h : (fun x : ℝ ↦ p.eval x) = fun x ↦ ∑ k ∈ p.support, p.coeff k * x ^ k := by
    ext x; rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [h]; exact ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_id.pow k)

private lemma continuous_traceSpectralHessianCLM_poly {s : Type*} [Fintype s] [DecidableEq s]
    (p : ℝ[X]) :
    Continuous (Matrix.traceSpectralHessianCLM (fun x : ℝ ↦ p.eval x) :
      selfAdjoint (Matrix s s ℂ) →
        selfAdjoint (Matrix s s ℂ) →L[ℝ] (selfAdjoint (Matrix s s ℂ) →L[ℝ] ℂ)) := by
  have heq : (Matrix.traceSpectralHessianCLM (fun x : ℝ ↦ p.eval x) :
      selfAdjoint (Matrix s s ℂ) →
        selfAdjoint (Matrix s s ℂ) →L[ℝ] (selfAdjoint (Matrix s s ℂ) →L[ℝ] ℂ)) =
      fderiv ℝ (Matrix.traceSpectralGradCLM (fun x : ℝ ↦ p.eval x) :
        selfAdjoint (Matrix s s ℂ) → selfAdjoint (Matrix s s ℂ) →L[ℝ] ℂ) :=
    funext fun A ↦ (Matrix.hasFDerivAt_traceSpectralGradCLM (polynomial_contDiff p) A).fderiv.symm
  rw [heq]
  exact (traceSpectralGradCLM_poly_contDiff p).continuous_fderiv one_ne_zero

theorem continuousOn_vonNeumannEntropyHessCLM {s : Type*} [Fintype s] [DecidableEq s] :
    ContinuousOn (vonNeumannEntropyHessCLM (s := s)) posDefSA := by
  by_cases hs : Nonempty s
  · refine continuousOn_iff_continuous_domRestrict.mpr
      (continuous_iff_continuousAt.mpr fun ⟨A, hA⟩ ↦ ?_)
    rw [← continuousWithinAt_iff_continuousAt_domRestrict _ hA]
    refine ContinuousAt.continuousWithinAt ?_
    set hH : (A : Matrix s s ℂ).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2
    obtain ⟨ia, -, hia⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
    obtain ⟨ib, -, hib⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hH.eigenvalues
    have hmin_pos : 0 < hH.eigenvalues ia := hA.eigenvalues_pos ia
    let δ : ℝ := hH.eigenvalues ia / 2
    have hδ_pos : 0 < δ := by positivity
    let a : ℝ := hH.eigenvalues ia - δ
    let b : ℝ := hH.eigenvalues ib + δ
    have ha_pos : 0 < a := by dsimp [a, δ]; linarith
    have hab : a ≤ b := by
      have := (hia.symm.trans_le (Finset.inf'_le hH.eigenvalues (Finset.mem_univ ib))).trans_eq
        hib.symm
      dsimp [a, b]; linarith
    let g : ℝ → ℝ := fun x ↦ -x⁻¹
    have hg_cont : ContinuousOn g (Set.Icc a b) :=
      (continuousOn_id.inv₀ fun x hx ↦ by dsimp; linarith [hx.1]).neg
    choose q hq using fun n : ℕ ↦
      exists_polynomial_near_of_continuousOn a b g hg_cont (1 / ((n : ℝ) + 1)) (by positivity)
    let rPoly : ℕ → ℝ[X] := fun n ↦
      (q n).sum fun k c ↦ Polynomial.C (c / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)
    let pPoly : ℕ → ℝ[X] := fun n ↦
      (rPoly n).sum fun k c ↦ Polynomial.C (c / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)
    have hr_deriv (n : ℕ) : (rPoly n).derivative = q n := by
      dsimp only [rPoly]; rw [Polynomial.sum_def, map_sum]
      conv_rhs => rw [(q n).as_sum_support_C_mul_X_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.derivative_C_mul_X_pow]
      simp [div_mul_cancel₀ _ (show ((k : ℝ) + 1) ≠ 0 by positivity)]
    have hp_deriv (n : ℕ) : (pPoly n).derivative = rPoly n := by
      dsimp only [pPoly]; rw [Polynomial.sum_def, map_sum]
      conv_rhs => rw [(rPoly n).as_sum_support_C_mul_X_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.derivative_C_mul_X_pow]
      simp [div_mul_cancel₀ _ (show ((k : ℝ) + 1) ≠ 0 by positivity)]
    have heig_mem : ∀ X ∈ Metric.ball A (δ / 2), ∀ i : s,
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr X.2).eigenvalues i ∈ Set.Icc a b :=
      fun X hX i ↦ by
        rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hX
        let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card s))
        set hX' := Matrix.isHermitian_iff_isSelfAdjoint.mpr X.2
        have hX_eig : hX'.eigenvalues i = hX'.eigenvalues₀ (e.symm i) := by
          simpa [e] using (congrArg hX'.eigenvalues (e.apply_symm_apply i).symm).trans
            (hX'.eigenvalues_apply_equivOfCardEq (e.symm i))
        have hH_eig : hH.eigenvalues i = hH.eigenvalues₀ (e.symm i) := by
          simpa [e] using (congrArg hH.eigenvalues (e.apply_symm_apply i).symm).trans
            (hH.eigenvalues_apply_equivOfCardEq (e.symm i))
        have hweyl := abs_lt.mp <| (hX'.abs_eigenvalues₀_sub_le_norm hH (e.symm i)).trans_lt hX
        have hlo := hia ▸ Finset.inf'_le hH.eigenvalues (Finset.mem_univ i)
        have hhi := hib ▸ Finset.le_sup' hH.eigenvalues (Finset.mem_univ i)
        rw [hX_eig]; rw [hH_eig] at hlo hhi
        exact ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    have hspec_Ioi : ∀ X ∈ Metric.ball A (δ / 2),
        ∀ i : s, 0 < (Matrix.isHermitian_iff_isSelfAdjoint.mpr X.2).eigenvalues i := fun X hX i ↦
      lt_of_lt_of_le ha_pos (heig_mem X hX i).1
    have htend : TendstoUniformlyOn (fun n X ↦
        (ContinuousLinearMap.compL ℝ (selfAdjoint (Matrix s s ℂ)) ℂ ℝ Complex.reCLM).comp
          (Matrix.traceSpectralHessianCLM (fun x : ℝ ↦ (pPoly n).eval x) X))
        vonNeumannEntropyHessCLM Filter.atTop (Metric.ball A (δ / 2)) := by
      refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
      let K : ℝ := (Fintype.card s : ℝ) ^ 2
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε (by positivity : 0 < K + 1))
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn X hX ↦ ?_⟩
      rw [dist_comm, dist_eq_norm]
      have hbound : ‖(ContinuousLinearMap.compL ℝ (selfAdjoint (Matrix s s ℂ)) ℂ ℝ
          Complex.reCLM).comp (Matrix.traceSpectralHessianCLM (fun x : ℝ ↦ (pPoly n).eval x) X) -
          vonNeumannEntropyHessCLM X‖ ≤ K / ((n : ℝ) + 1) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun G ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun H ↦ ?_
        change |RCLike.re (Matrix.traceSpectralHessianCLM (fun x : ℝ ↦ (pPoly n).eval x) X G H) -
            RCLike.re (Matrix.traceSpectralHessianCLM Real.negMulLog X G H)| ≤
          K / ((n : ℝ) + 1) * ‖G‖ * ‖H‖
        rw [← map_sub, Matrix.traceSpectralHessianCLM_apply_eq_sum,
          Matrix.traceSpectralHessianCLM_apply_eq_sum]
        set hX' := Matrix.isHermitian_iff_isSelfAdjoint.mpr X.2
        set U : Matrix s s ℂ := ↑hX'.eigenvectorUnitary
        have hU : U ∈ unitary (Matrix s s ℂ) := hX'.eigenvectorUnitary.2
        have hnM (M : selfAdjoint (Matrix s s ℂ)) : ‖Uᴴ * (M : Matrix s s ℂ) * U‖ = ‖M‖ := by
          change ‖Uᴴ * (M : Matrix s s ℂ) * U‖ = ‖(M : Matrix s s ℂ)‖
          rw [CStarRing.norm_mul_mem_unitary _ hU,
            CStarRing.norm_mem_unitary_mul _
              ((Matrix.star_eq_conjTranspose U) ▸ Unitary.star_mem hU)]
        have hd_diff (i j : s) :
            |dslope (deriv (fun x : ℝ ↦ (pPoly n).eval x)) (hX'.eigenvalues i)
                (hX'.eigenvalues j) -
              dslope (deriv Real.negMulLog) (hX'.eigenvalues i) (hX'.eigenvalues j)| ≤
              1 / ((n : ℝ) + 1) := by
          have hp_eq : deriv (fun x : ℝ ↦ (pPoly n).eval x) = fun x ↦ (rPoly n).eval x := by
            ext x; rw [Polynomial.deriv, hp_deriv n]
          have hxi := heig_mem X hX i; have hxj := heig_mem X hX j
          have hf_c1 : ContDiffOn ℝ 1 (deriv Real.negMulLog) (Set.Ioi 0) := by
            have hd_eq : Set.EqOn (deriv Real.negMulLog) (fun x ↦ -(1 + Real.log x))
                (Set.Ioi 0) := fun x hx ↦ (Real.deriv_negMulLog hx.ne').trans (by ring)
            have hlog1 : ContDiffOn ℝ 1 Real.log (Set.Ioi 0) :=
              Real.contDiffOn_log.mono fun _ hx h0 ↦ hx.ne' h0
            exact ((contDiffOn_const.add hlog1).neg).congr hd_eq
          have hint1 : dslope (deriv (fun x : ℝ ↦ (pPoly n).eval x)) (hX'.eigenvalues i)
              (hX'.eigenvalues j) = Matrix.dividedDiffMatrix (fun x ↦ (rPoly n).eval x)
              (X : Matrix s s ℂ) hX' i j := by
            rw [Matrix.dividedDiffMatrix_apply, hp_eq]
          have hint2 : dslope (deriv Real.negMulLog) (hX'.eigenvalues i) (hX'.eigenvalues j) =
              Matrix.dividedDiffMatrix (deriv Real.negMulLog) (X : Matrix s s ℂ) hX' i j :=
            (Matrix.dividedDiffMatrix_apply (deriv Real.negMulLog) (X : Matrix s s ℂ) hX' i j).symm
          rw [hint1, hint2,
            Matrix.dividedDiffMatrix_eq_integral isOpen_univ convex_univ
              (polynomial_contDiff (rPoly n)).contDiffOn _ hX' (Set.subset_univ _) i j,
            Matrix.dividedDiffMatrix_eq_integral isOpen_Ioi (convex_Ioi 0) hf_c1 _ hX'
              (fun _ hz ↦ by
                obtain ⟨k, rfl⟩ := hX'.spectrum_real_eq_range_eigenvalues ▸ hz
                exact hspec_Ioi X hX k) i j]
          have hseg_c1 : IntervalIntegrable (fun t : ℝ ↦
              deriv (fun x ↦ (rPoly n).eval x) ((1 - t) * hX'.eigenvalues i +
                t * hX'.eigenvalues j)) MeasureTheory.volume 0 1 := by
            have hcon : deriv (fun x : ℝ ↦ (rPoly n).eval x) = fun x ↦ (q n).eval x := by
              ext x; rw [Polynomial.deriv, hr_deriv n]
            rw [hcon]
            exact ((polynomial_contDiff (n := 0) (q n)).continuous.comp
              (by fun_prop)).intervalIntegrable 0 1
          have hseg_c2 : IntervalIntegrable (fun t : ℝ ↦
              deriv (deriv Real.negMulLog) ((1 - t) * hX'.eigenvalues i + t * hX'.eigenvalues j))
              MeasureTheory.volume 0 1 := by
            refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
            have hderiv2 : Set.EqOn (deriv (deriv Real.negMulLog)) g (Set.Ioi 0) := fun x _ ↦ by
              change deriv (deriv Real.negMulLog) x = -x⁻¹
              simpa [Function.iterate_succ_apply'] using Real.deriv2_negMulLog x
            refine ContinuousOn.congr (f := fun t ↦ g ((1 - t) * hX'.eigenvalues i +
                t * hX'.eigenvalues j)) ?_ fun t ht ↦ ?_
            · exact hg_cont.comp (by fun_prop) fun _ ht ↦
                convex_Icc a b hxi hxj (sub_nonneg.mpr ht.2) ht.1 (by ring)
            · exact hderiv2 (lt_of_lt_of_le ha_pos (by
                have hmem := convex_Icc a b hxi hxj (sub_nonneg.mpr ht.2) ht.1 (by ring)
                simpa [smul_eq_mul] using hmem.1))
          rw [← intervalIntegral.integral_sub hseg_c1 hseg_c2, ← Real.norm_eq_abs]
          refine le_trans (b := (1 / ((n : ℝ) + 1)) * |(1 : ℝ) - 0|)
            (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_) (by simp)
          rw [Set.uIoc_of_le zero_le_one] at ht
          have ht_mem := convex_Icc a b hxi hxj (sub_nonneg.mpr ht.2) ht.1.le (by ring)
          rw [Real.norm_eq_abs, show deriv (fun x ↦ (rPoly n).eval x)
              ((1 - t) * hX'.eigenvalues i + t * hX'.eigenvalues j) =
              (q n).eval ((1 - t) * hX'.eigenvalues i + t * hX'.eigenvalues j) by
            rw [Polynomial.deriv, hr_deriv n],
            show deriv (deriv Real.negMulLog)
              ((1 - t) * hX'.eigenvalues i + t * hX'.eigenvalues j) =
              g ((1 - t) * hX'.eigenvalues i + t * hX'.eigenvalues j) by
              simpa [Function.iterate_succ_apply'] using Real.deriv2_negMulLog _]
          exact (hq n _ ht_mem).le
        rw [← Finset.sum_sub_distrib, map_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hrow (i : s) : |RCLike.re ((∑ j : s, ((dslope (deriv (fun x : ℝ ↦ (pPoly n).eval x))
              (hX'.eigenvalues i) (hX'.eigenvalues j) : ℝ) : ℂ) *
              (Uᴴ * (G : Matrix s s ℂ) * U) i j * (Uᴴ * (H : Matrix s s ℂ) * U) j i) -
            (∑ j : s, ((dslope (deriv Real.negMulLog) (hX'.eigenvalues i)
              (hX'.eigenvalues j) : ℝ) : ℂ) *
              (Uᴴ * (G : Matrix s s ℂ) * U) i j * (Uᴴ * (H : Matrix s s ℂ) * U) j i))| ≤
            (Fintype.card s : ℝ) * (1 / ((n : ℝ) + 1) * ‖G‖ * ‖H‖) := by
          rw [← Finset.sum_sub_distrib, map_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans
            (b := ∑ _j : s, (1 / ((n : ℝ) + 1) * (‖G‖ * ‖H‖)))
            (Finset.sum_le_sum fun j _ ↦ ?_) (le_of_eq (by simp; ring)))
          have hfac : ((dslope (deriv (fun x : ℝ ↦ (pPoly n).eval x)) (hX'.eigenvalues i)
                (hX'.eigenvalues j) : ℝ) : ℂ) *
                (Uᴴ * (G : Matrix s s ℂ) * U) i j * (Uᴴ * (H : Matrix s s ℂ) * U) j i -
              ((dslope (deriv Real.negMulLog) (hX'.eigenvalues i)
                (hX'.eigenvalues j) : ℝ) : ℂ) *
                (Uᴴ * (G : Matrix s s ℂ) * U) i j * (Uᴴ * (H : Matrix s s ℂ) * U) j i =
              ((dslope (deriv (fun x : ℝ ↦ (pPoly n).eval x)) (hX'.eigenvalues i)
                (hX'.eigenvalues j) -
                dslope (deriv Real.negMulLog) (hX'.eigenvalues i) (hX'.eigenvalues j) : ℝ) : ℂ) *
                ((Uᴴ * (G : Matrix s s ℂ) * U) i j * (Uᴴ * (H : Matrix s s ℂ) * U) j i) := by
            rw [Complex.ofReal_sub]; ring
          rw [hfac]
          refine (Complex.abs_re_le_norm _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul]
          refine mul_le_mul (hd_diff i j)
            (mul_le_mul ((Matrix.norm_apply_le_l2_opNorm _ i j).trans_eq (hnM G))
              ((Matrix.norm_apply_le_l2_opNorm _ j i).trans_eq (hnM H)) (norm_nonneg _)
              (norm_nonneg _)) (by positivity) (by positivity)
        exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (by dsimp [K]; simp; ring)
      exact hbound.trans_lt (by
        have h1n : 1 / ((n : ℝ) + 1) < ε / (K + 1) :=
          (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN
        calc K / ((n : ℝ) + 1) = K * (1 / ((n : ℝ) + 1)) := by ring
          _ ≤ (K + 1) * (1 / ((n : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left h1n (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity))
    let postCLM : (selfAdjoint (Matrix s s ℂ) →L[ℝ] (selfAdjoint (Matrix s s ℂ) →L[ℝ] ℂ)) →L[ℝ]
        (selfAdjoint (Matrix s s ℂ) →L[ℝ] (selfAdjoint (Matrix s s ℂ) →L[ℝ] ℝ)) :=
      ContinuousLinearMap.compL ℝ (selfAdjoint (Matrix s s ℂ))
        (selfAdjoint (Matrix s s ℂ) →L[ℝ] ℂ) (selfAdjoint (Matrix s s ℂ) →L[ℝ] ℝ)
        (ContinuousLinearMap.compL ℝ (selfAdjoint (Matrix s s ℂ)) ℂ ℝ Complex.reCLM)
    have hcont_poly (n : ℕ) : ContinuousOn (fun X ↦
        (ContinuousLinearMap.compL ℝ (selfAdjoint (Matrix s s ℂ)) ℂ ℝ Complex.reCLM).comp
          (Matrix.traceSpectralHessianCLM (fun x : ℝ ↦ (pPoly n).eval x) X))
        (Metric.ball A (δ / 2)) :=
      (postCLM.continuous.comp (continuous_traceSpectralHessianCLM_poly (pPoly n))).continuousOn
    exact (htend.continuousOn (.of_forall hcont_poly)).continuousAt
      (Metric.ball_mem_nhds A (by positivity))
  · let : IsEmpty s := not_nonempty_iff.mp hs
    let : Subsingleton (selfAdjoint (Matrix s s ℂ)) :=
      ⟨fun a b ↦ Subtype.ext (Matrix.ext fun i _ ↦ isEmptyElim i)⟩
    exact continuous_of_discreteTopology.continuousOn

/-- `vonNeumannEntropySA` is `C²` on the open positive-definite cone `posDefSA`. -/
theorem contDiffOn_vonNeumannEntropySA {s : Type*} [Fintype s] [DecidableEq s] :
    ContDiffOn ℝ 2 (vonNeumannEntropySA (s := s)) posDefSA := by
  have h1 : ContDiffOn ℝ 1 (vonNeumannEntropyGradCLM (s := s)) posDefSA := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro A hA
    refine ⟨posDefSA, mem_nhdsWithin_of_mem_nhds (isOpen_posDefSA.mem_nhds hA),
      fun h ↦ by simp at h, vonNeumannEntropyHessCLM,
      fun X hX ↦ (hasFDerivAt_vonNeumannEntropyGradCLM hX).hasFDerivWithinAt,
      contDiffOn_zero.mpr continuousOn_vonNeumannEntropyHessCLM⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
  intro A hA
  exact ⟨posDefSA, mem_nhdsWithin_of_mem_nhds (isOpen_posDefSA.mem_nhds hA),
    fun h ↦ by simp at h, vonNeumannEntropyGradCLM,
    fun X hX ↦ (hasFDerivAt_vonNeumannEntropySA hX).hasFDerivWithinAt, h1⟩

/-- `vonNeumannEntropyHerm` is `C²` on the open set `posDefHermSet`. -/
theorem contDiffOn_vonNeumannEntropyHerm {s : Type*} [Fintype s] [DecidableEq s] :
    ContDiffOn ℝ 2 (vonNeumannEntropyHerm (s := s)) posDefHermSet :=
  contDiffOn_vonNeumannEntropySA.comp (hermProjCLM (s := s)).contDiff.contDiffOn
    (Set.Subset.refl _)

/-- First Fréchet derivative of `vonNeumannEntropyHerm` at positive-definite `A` in
direction `H`. -/
theorem hasFDerivAt_vonNeumannEntropyHerm {s : Type*} [Fintype s] [DecidableEq s]
    {A : Matrix s s ℂ} (hA : A.PosDef) :
    HasFDerivAt (vonNeumannEntropyHerm (s := s))
      ((vonNeumannEntropyGradCLM (hermProjCLM A)).comp hermProjCLM) A :=
  (hasFDerivAt_vonNeumannEntropySA (mem_posDefHermSet_of_posDef hA)).comp A
    hermProjCLM.hasFDerivAt

theorem fderiv_vonNeumannEntropyHerm_of_posDef {s : Type*} [Fintype s] [DecidableEq s]
    {A : Matrix s s ℂ} (hA : A.PosDef) {H : Matrix s s ℂ} (hH : H.IsHermitian) :
    fderiv ℝ vonNeumannEntropyHerm A H =
      -RCLike.re ((1 + cfc Real.log A) * H).trace := by
  rw [(hasFDerivAt_vonNeumannEntropyHerm hA).fderiv, ContinuousLinearMap.comp_apply,
    vonNeumannEntropyGradCLM_apply, hermProjCLM_of_isHermitian hA.isHermitian,
    hermProjCLM_of_isHermitian hH]
  have hcongr : cfc (deriv Real.negMulLog) A = cfc (fun x : ℝ ↦ -(1 + Real.log x)) A :=
    cfc_congr fun x hx ↦ by
      obtain ⟨i, rfl⟩ := hA.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hx
      exact (Real.deriv_negMulLog (hA.eigenvalues_pos i).ne').trans (by ring)
  rw [hcongr, cfc_neg, cfc_add A (fun _ : ℝ ↦ (1 : ℝ)) Real.log
      ((A.finite_real_spectrum).continuousOn _) ((A.finite_real_spectrum).continuousOn _),
    cfc_const (1 : ℝ) A hA.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, one_smul,
    Matrix.neg_mul, Matrix.trace_neg, map_neg]

theorem fderiv_vonNeumannEntropyHerm_of_trace_zero {s : Type*} [Fintype s] [DecidableEq s]
    {A : Matrix s s ℂ} (hA : A.PosDef) {H : Matrix s s ℂ} (hH : H.IsHermitian)
    (htr : H.trace = 0) :
    fderiv ℝ vonNeumannEntropyHerm A H = -RCLike.re (H * cfc Real.log A).trace := by
  rw [fderiv_vonNeumannEntropyHerm_of_posDef hA hH, add_mul, Matrix.one_mul, Matrix.trace_add, htr,
    zero_add, Matrix.trace_mul_comm _ H]

theorem fderiv2_vonNeumannEntropyHerm_of_posDef {s : Type*} [Fintype s] [DecidableEq s]
    {A : Matrix s s ℂ} (hA : A.PosDef) (G H : Matrix s s ℂ) :
    fderiv ℝ (fderiv ℝ vonNeumannEntropyHerm) A G H =
      RCLike.re (Matrix.traceSpectralHessianCLM Real.negMulLog
        (hermProjCLM A) (hermProjCLM G) (hermProjCLM H)) := by
  let L : (selfAdjoint (Matrix s s ℂ) →L[ℝ] ℝ) →L[ℝ] (Matrix s s ℂ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (Matrix s s ℂ) (selfAdjoint (Matrix s s ℂ)) ℝ).flip hermProjCLM
  have hdf_ev : fderiv ℝ (vonNeumannEntropyHerm (s := s)) =ᶠ[𝓝 A]
      fun X ↦ L (vonNeumannEntropyGradCLM (hermProjCLM X)) := by
    filter_upwards [isOpen_posDefHermSet.mem_nhds (mem_posDefHermSet_of_posDef hA)] with X hX
    exact ((hasFDerivAt_vonNeumannEntropySA hX).comp X hermProjCLM.hasFDerivAt).fderiv
  have hgA := (hasFDerivAt_vonNeumannEntropyGradCLM (mem_posDefHermSet_of_posDef hA)).comp A
    hermProjCLM.hasFDerivAt
  have hd2 := ((L.hasFDerivAt (x := vonNeumannEntropyGradCLM (hermProjCLM A))).comp A hgA
    ).congr_of_eventuallyEq hdf_ev
  rw [hd2.fderiv]
  rfl

/-- Concavity of von Neumann entropy: `Re D²S(A)(H, H) ≤ 0` for positive-definite `A`. -/
theorem re_traceSpectralHessianCLM_self_negMulLog_nonpos {s : Type*} [Fintype s] [DecidableEq s]
    {A : selfAdjoint (Matrix s s ℂ)} (hA : A ∈ posDefSA) (H : selfAdjoint (Matrix s s ℂ)) :
    RCLike.re (Matrix.traceSpectralHessianCLM Real.negMulLog A H H) ≤ 0 := by
  rw [Matrix.re_traceSpectralHessianCLM_self_eq_sum]
  refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
  refine mul_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  set hH : (A : Matrix s s ℂ).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2
  have hpos (k : s) : 0 < hH.eigenvalues k := hA.eigenvalues_pos k
  rcases eq_or_ne (hH.eigenvalues i) (hH.eigenvalues j) with hij | hij
  · rw [← hij, dslope_same]
    have : deriv (fun x : ℝ ↦ -(1 + Real.log x)) (hH.eigenvalues i) = -(hH.eigenvalues i)⁻¹ := by
      simp [Real.deriv_log]
    have hev : deriv Real.negMulLog =ᶠ[𝓝 (hH.eigenvalues i)] fun x ↦ -(1 + Real.log x) := by
      filter_upwards [isOpen_Ioi.mem_nhds (hpos i)] with x hx
      exact (Real.deriv_negMulLog hx.ne').trans (by ring)
    rw [hev.deriv_eq, this]; exact neg_nonpos.mpr (inv_nonneg.mpr (hpos i).le)
  · rw [dslope_of_ne _ hij.symm, slope_def_field,
      Real.deriv_negMulLog (hpos j).ne', Real.deriv_negMulLog (hpos i).ne']
    have hdiff : (-Real.log (hH.eigenvalues j) - 1) - (-Real.log (hH.eigenvalues i) - 1) =
        -(Real.log (hH.eigenvalues j) - Real.log (hH.eigenvalues i)) := by ring
    rw [hdiff, neg_div]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hlog : 0 < Real.log (hH.eigenvalues j) - Real.log (hH.eigenvalues i) :=
        sub_pos.mpr (Real.log_lt_log (hpos i) hlt)
      exact neg_nonpos.mpr (div_nonneg hlog.le (sub_pos.mpr hlt).le)
    · have hlog : Real.log (hH.eigenvalues j) - Real.log (hH.eigenvalues i) < 0 :=
        sub_neg.mpr (Real.log_lt_log (hpos j) hgt)
      exact neg_nonpos.mpr (div_nonneg_of_nonpos hlog.le (sub_neg.mpr hgt).le)

end EntropyFrechetCalculus

/-! ### Section 4.1: Discrete Unconditional Entropy Update and Spohn's Formula -/

section Section41Unconditional

open scoped Matrix.Norms.L2Operator

/-- **Discrete first-order entropy update (`main.tex`, ll. 601–612)**: for Hermitian $H$,
bounded $L$, and faithful density matrix $\rho > 0$, $\mathcal{V}_s(\tau)\rho$ remains positive
definite for small $\tau \ge 0$ and satisfies
$S(\mathcal{V}_s(\tau)\rho) = S(\rho) - \tau\,\mathrm{Re}\,\mathrm{tr}(\rho\,\mathcal{L}(\ln\rho))
+ O(\tau^2)$. -/
theorem exists_abs_vonNeumannEntropy_uncondStep_sub_le {s : Type*} [Fintype s] [DecidableEq s]
    {H : Matrix s s ℂ} (hH : H.IsHermitian) (L : Matrix s s ℂ) {ρ : Matrix s s ℂ}
    (hρ : ρ.IsDensityMatrix) (hρ_pd : ρ.PosDef) :
    ∃ τ₀ > 0, ∃ C : ℝ, ∀ τ ∈ Set.Icc (0 : ℝ) τ₀,
      (uncondStep (stepUnitary τ H L) qubitZeroState ρ).PosDef ∧
      |(uncondStep (stepUnitary τ H L) qubitZeroState ρ).vonNeumannEntropy -
        (ρ.vonNeumannEntropy -
          τ * RCLike.re (ρ * heisenbergGKLS H (fun _ : Unit ↦ L) (cfc Real.log ρ)).trace)| ≤
        C * τ ^ 2 := by
  obtain ⟨Cf, hCf⟩ := exists_norm_uncondStep_sub_le_sq hH L ρ
  let G := singleGKLS H L ρ
  have hG_herm : G.IsHermitian := by
    change (singleGKLS H L ρ)ᴴ = singleGKLS H L ρ
    rw [singleGKLS_def, ← Matrix.gklsGenerator_conjTranspose hH _ ρ, hρ.isHermitian.eq]
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_posDefHermSet ρ
    (mem_posDefHermSet_of_posDef hρ_pd)
  let r : ℝ := δ / 2; have hr_pos : 0 < r := by positivity
  have hcb_sub : Metric.closedBall ρ r ⊆ posDefHermSet :=
    Metric.closedBall_subset_ball (by dsimp [r]; linarith) |>.trans hball
  have hc_cb : IsCompact (Metric.closedBall ρ r) := isCompact_closedBall ρ r
  have hf1_cont : ContinuousOn (fderiv ℝ (vonNeumannEntropyHerm (s := s)))
      (Metric.closedBall ρ r) :=
    ((contDiffOn_vonNeumannEntropyHerm.continuousOn_fderivWithin
      (isOpen_posDefHermSet.uniqueDiffOn) (by norm_num)).congr
        (fun _ hx ↦ (fderivWithin_of_isOpen isOpen_posDefHermSet hx).symm)).mono hcb_sub
  have hdf_c1 : ContDiffOn ℝ 1 (fderiv ℝ (vonNeumannEntropyHerm (s := s))) posDefHermSet :=
    (contDiffOn_vonNeumannEntropyHerm.fderivWithin
      (isOpen_posDefHermSet.uniqueDiffOn) (m := 1) (by rfl)).congr
        fun _ hx ↦ (fderivWithin_of_isOpen isOpen_posDefHermSet hx).symm
  have hf2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ (vonNeumannEntropyHerm (s := s))))
      (Metric.closedBall ρ r) :=
    ((hdf_c1.continuousOn_fderivWithin isOpen_posDefHermSet.uniqueDiffOn le_rfl).congr
      (fun _ hx ↦ (fderivWithin_of_isOpen isOpen_posDefHermSet hx).symm)).mono hcb_sub
  obtain ⟨M₁, hM₁⟩ := hc_cb.exists_bound_of_continuousOn hf1_cont
  obtain ⟨M₂, hM₂⟩ := hc_cb.exists_bound_of_continuousOn hf2_cont
  let M₁' := max M₁ 0; let M₂' := max M₂ 0; let Cf' := max Cf 0
  have hCf_op (τ : ℝ) (hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1) :
      ‖uncondStep (stepUnitary τ H L) qubitZeroState ρ - (ρ + (τ : ℂ) • G)‖ ≤ Cf' * τ ^ 2 :=
    (Matrix.l2_opNorm_le_frobeniusNorm _).trans <| open scoped Matrix.Norms.Frobenius in
      (hCf τ hτ_mem).trans (mul_le_mul_of_nonneg_right (le_max_left Cf 0) (sq_nonneg τ))
  let B : ℝ := ‖G‖ + Cf' + 1; have hB_pos : 0 < B := by positivity
  let τ₀ : ℝ := min 1 (r / B)
  have hτ₀_pos : 0 < τ₀ := lt_min zero_lt_one (div_pos hr_pos hB_pos)
  refine ⟨τ₀, hτ₀_pos, M₁' * Cf' + M₂' * ‖G‖ ^ 2, fun τ ⟨hτ, hτ_le⟩ ↦ ?_⟩
  have hτ1 : τ ≤ 1 := hτ_le.trans (min_le_left _ _)
  have hτ_B : τ * B ≤ r :=
    (mul_le_mul_of_nonneg_right (hτ_le.trans (min_le_right _ _)) hB_pos.le).trans_eq
      (div_mul_cancel₀ r hB_pos.ne')
  let Mτ := uncondStep (stepUnitary τ H L) qubitZeroState ρ; let Lτ := ρ + (τ : ℂ) • G
  have hMτ_herm : Mτ.IsHermitian :=
    (posSemidef_uncondStep posSemidef_qubitZeroState hρ.posSemidef).isHermitian
  have hLτ_cb (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) τ) : ρ + (u : ℂ) • G ∈ Metric.closedBall ρ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hu.1]
    calc u * ‖G‖ ≤ τ * ‖G‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg G)
      _ ≤ τ * B := mul_le_mul_of_nonneg_left (by dsimp [B]; linarith [le_max_right Cf 0]) hτ
      _ ≤ r := hτ_B
  have hLτ_mem : Lτ ∈ Metric.closedBall ρ r := hLτ_cb τ ⟨hτ, le_rfl⟩
  have hMτ_Lτ : ‖Mτ - Lτ‖ ≤ Cf' * τ ^ 2 := hCf_op τ ⟨hτ, hτ1⟩
  have hMτ_mem : Mτ ∈ Metric.closedBall ρ r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖Mτ - ρ‖ = ‖(Mτ - Lτ) + (Lτ - ρ)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖Mτ - Lτ‖ + ‖Lτ - ρ‖ := norm_add_le _ _
      _ ≤ Cf' * τ ^ 2 + τ * ‖G‖ := by
        refine add_le_add hMτ_Lτ ?_
        dsimp [Lτ]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ]
      _ ≤ Cf' * τ + τ * ‖G‖ := add_le_add
        (mul_le_mul_of_nonneg_left (by nlinarith : τ ^ 2 ≤ τ) (le_max_right Cf 0)) le_rfl
      _ ≤ τ * B := by dsimp [B]; nlinarith
      _ ≤ r := hτ_B
  have hMτ_pd : Mτ.PosDef := by
    have hmem : Mτ ∈ posDefHermSet := hcb_sub hMτ_mem
    change (hermProjCLM Mτ : Matrix s s ℂ).PosDef at hmem
    rwa [hermProjCLM_of_isHermitian hMτ_herm] at hmem
  refine ⟨hMτ_pd, ?_⟩
  let F := vonNeumannEntropyHerm (s := s)
  have hdF : ∀ X ∈ posDefHermSet, DifferentiableAt ℝ F X := fun X hX ↦
    ((contDiffOn_vonNeumannEntropyHerm.differentiableOn (by norm_num)).differentiableAt
      (isOpen_posDefHermSet.mem_nhds hX))
  have hdf2 : ∀ X ∈ posDefHermSet, DifferentiableAt ℝ (fderiv ℝ F) X := fun X hX ↦
    (hdf_c1.differentiableOn one_ne_zero).differentiableAt (isOpen_posDefHermSet.mem_nhds hX)
  have h_piece1 : |F Mτ - F Lτ| ≤ M₁' * Cf' * τ ^ 2 := by
    have hsub := (convex_closedBall ρ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun X hX ↦ (hdF X (hcb_sub hX)).hasFDerivAt.hasFDerivWithinAt)
      (fun X hX ↦ (hM₁ X hX).trans (le_max_left M₁ 0)) hLτ_mem hMτ_mem
    rw [Real.norm_eq_abs] at hsub
    exact hsub.trans ((mul_le_mul_of_nonneg_left hMτ_Lτ (le_max_right M₁ 0)).trans_eq (by ring))
  let γ : ℝ → Matrix s s ℂ := fun u ↦ ρ + (u : ℂ) • G
  have hγ (u : ℝ) : HasDerivAt γ G u := by
    have heq : γ = fun u : ℝ ↦ ρ + u • G := funext fun u ↦ by simp [γ]
    rw [heq]; simpa using ((hasDerivAt_id u).smul_const G).const_add ρ
  let ψ : ℝ → ℝ := fun u ↦ F (γ u); let ψ' : ℝ → ℝ := fun u ↦ fderiv ℝ F (γ u) G
  have hψ (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) τ) : HasDerivAt ψ (ψ' u) u :=
    (hdF (γ u) (hcb_sub (hLτ_cb u hu))).hasFDerivAt.comp_hasDerivAt u (hγ u)
  have hψ' (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) τ) :
      HasDerivAt ψ' (fderiv ℝ (fderiv ℝ F) (γ u) G G) u :=
    ((ContinuousLinearMap.apply ℝ ℝ G).hasFDerivAt.comp (γ u)
      (hdf2 (γ u) (hcb_sub (hLτ_cb u hu))).hasFDerivAt).comp_hasDerivAt u (hγ u)
  have hψ'_bound (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) τ) : |ψ' u - ψ' 0| ≤ M₂' * ‖G‖ ^ 2 * τ := by
    have hsub := (convex_Icc (0 : ℝ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv ↦ (hψ' v hv).hasDerivWithinAt)
      (fun v hv ↦ by
        rw [Real.norm_eq_abs]
        calc |fderiv ℝ (fderiv ℝ F) (γ v) G G|
            = ‖fderiv ℝ (fderiv ℝ F) (γ v) G G‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ (fderiv ℝ F) (γ v)‖ * ‖G‖ * ‖G‖ := ContinuousLinearMap.le_opNorm₂ _ G G
          _ ≤ M₂' * ‖G‖ * ‖G‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              ((hM₂ (γ v) (hLτ_cb v hv)).trans (le_max_left M₂ 0)) (norm_nonneg G)) (norm_nonneg G)
          _ = M₂' * ‖G‖ ^ 2 := by ring)
      ⟨le_rfl, hτ⟩ hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hu.1] at hsub
    exact hsub.trans (mul_le_mul_of_nonneg_left hu.2 (by positivity))
  have h_piece2 : |F Lτ - F ρ - τ * fderiv ℝ F ρ G| ≤ M₂' * ‖G‖ ^ 2 * τ ^ 2 := by
    have hsub := (convex_Icc (0 : ℝ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u ↦ ψ u - u * ψ' 0) (f' := fun u ↦ ψ' u - ψ' 0)
      (fun u hu ↦ ((hψ u hu).sub (by simpa using (hasDerivAt_id u).mul_const (ψ' 0))
        ).hasDerivWithinAt)
      (fun u hu ↦ by rw [Real.norm_eq_abs]; exact hψ'_bound u hu) ⟨le_rfl, hτ⟩ ⟨hτ, le_rfl⟩
    have hlhs : ψ τ - τ * ψ' 0 - (ψ 0 - 0 * ψ' 0) = F Lτ - F ρ - τ * fderiv ℝ F ρ G := by
      simp [ψ, ψ', γ, Lτ]; ring
    rw [Real.norm_eq_abs, hlhs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hτ] at hsub
    exact hsub.trans_eq (by ring)
  have hf_grad : fderiv ℝ F ρ G =
      -RCLike.re (ρ * heisenbergGKLS H (fun _ : Unit ↦ L) (cfc Real.log ρ)).trace := by
    rw [fderiv_vonNeumannEntropyHerm_of_trace_zero hρ_pd hG_herm
        (by dsimp [G]; rw [singleGKLS_def]; exact Matrix.trace_gklsGenerator_apply H _ ρ),
      show G = Matrix.gklsGenerator H (fun _ : Unit ↦ L) ρ from singleGKLS_def H L ▸ rfl,
      trace_mul_heisenbergGKLS H (fun _ : Unit ↦ L) ρ (cfc Real.log ρ)]
  rw [← vonNeumannEntropyHerm_of_isHermitian hMτ_herm,
    ← vonNeumannEntropyHerm_of_isHermitian hρ.isHermitian]
  change |F Mτ - (F ρ - _)| ≤ _
  rw [show F Mτ - (F ρ - τ * RCLike.re (ρ * heisenbergGKLS H (fun _ : Unit ↦ L)
      (cfc Real.log ρ)).trace) = (F Mτ - F Lτ) + (F Lτ - F ρ - τ * fderiv ℝ F ρ G) by
    rw [hf_grad]; ring]
  exact (abs_add_le _ _).trans (by nlinarith)

/-- **Positivity-definite preservation along the GKLS semigroup**: if $H$ is Hermitian and $\rho_0$
is positive definite, then $\rho(t) = e^{t\mathcal{L}^\star}(\rho_0)$ remains positive definite
for every $t \ge 0$. -/
theorem posDef_superopExp_gklsGenerator {s ι : Type*} [Fintype s] [Fintype ι]
    {H : Matrix s s ℂ} (hH : H.IsHermitian) (L : ι → Matrix s s ℂ) {ρ₀ : Matrix s s ℂ}
    (hρ₀ : ρ₀.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    (Matrix.superopExp t (Matrix.gklsGenerator H L) ρ₀).PosDef := by
  classical
  have hqds := Matrix.isQDSGenerator_gklsGenerator hH L
  have hρ_herm (u : ℝ) (hu : 0 ≤ u) :
      (Matrix.superopExp u (Matrix.gklsGenerator H L) ρ₀).IsHermitian :=
    ((Matrix.isQDSGenerator_def _).mp hqds u hu).1.isHermitian hρ₀.isHermitian
  have hρ_psd (u : ℝ) (hu : 0 ≤ u) :
      (Matrix.superopExp u (Matrix.gklsGenerator H L) ρ₀).PosSemidef :=
    ((Matrix.isQDSGenerator_def _).mp hqds u hu).1.posSemidef hρ₀.posSemidef
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hρ_herm t ht) fun x hx ↦ ?_
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa [Matrix.superopExp_zero] using hρ₀.dotProduct_mulVec_pos hx
  let K : Matrix s s ℂ := (-Complex.I) • H - (1 / 2 : ℂ) • ∑ k : ι, (L k)ᴴ * L k
  have hK_adj : Kᴴ = Complex.I • H - (1 / 2 : ℂ) • ∑ k : ι, (L k)ᴴ * L k := by
    simp only [K, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq, RCLike.star_def,
      map_neg, Complex.conj_I, neg_neg, map_div₀, map_one, map_ofNat]
  let ρ : ℝ → Matrix s s ℂ := fun u ↦ Matrix.superopExp u (Matrix.gklsGenerator H L) ρ₀
  let g : ℝ → Matrix s s ℂ := fun u ↦
    NormedSpace.exp ((t - u) • K) * ρ u * NormedSpace.exp ((t - u) • Kᴴ)
  let h : ℝ → ℝ := fun u ↦ RCLike.re (star x ⬝ᵥ (g u) *ᵥ x)
  have hℒ_comm (u : ℝ) :
      Matrix.superopExp u (Matrix.gklsGenerator H L) (Matrix.gklsGenerator H L ρ₀) =
        Matrix.gklsGenerator H L (ρ u) := by
    rw [Matrix.superopExp_def]
    exact congrArg (fun f : Matrix s s ℂ →L[ℂ] Matrix s s ℂ ↦ f ρ₀)
      ((Commute.refl (LinearMap.toContinuousLinearMap (Matrix.gklsGenerator H L))).smul_left
        u).exp_left.eq
  have hexp_entry (A : Matrix s s ℂ) (u : ℝ) (i j : s) :
      HasDerivAt (fun r : ℝ ↦ (NormedSpace.exp ((t - r) • A)) i j)
        ((-(NormedSpace.exp ((t - u) • A) * A)) i j) u := by
    let : NormedAlgebra ℝ (Matrix s s ℂ) := Matrix.l2OpNormedAlgebraReal
    let ev : Matrix s s ℂ →L[ℝ] ℂ := LinearMap.mkContinuous
      { toFun := fun M : Matrix s s ℂ ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun M ↦ by
        change ‖M i j‖ ≤ 1 * ‖M‖; rw [one_mul]; exact Matrix.norm_apply_le_l2_opNorm M i j
    exact ev.hasFDerivAt.comp_hasDerivAt u <| by
      simpa [neg_smul, one_smul] using
        (hasDerivAt_exp_smul_const A (t - u)).scomp u ((hasDerivAt_id u).const_sub t)
  have hmul_entry {A B : ℝ → Matrix s s ℂ} {A' B' : Matrix s s ℂ} {u : ℝ}
      (hA : ∀ i j, HasDerivAt (fun r ↦ A r i j) (A' i j) u)
      (hB : ∀ i j, HasDerivAt (fun r ↦ B r i j) (B' i j) u) (i j : s) :
      HasDerivAt (fun r ↦ (A r * B r) i j) ((A' * B u + A u * B') i j) u := by
    simpa [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using
      HasDerivAt.fun_sum fun k _ ↦ (hA i k).mul (hB k j)
  have hh_deriv (u : ℝ) : HasDerivAt h (RCLike.re (star x ⬝ᵥ (NormedSpace.exp ((t - u) • K) *
      (∑ k : ι, L k * ρ u * (L k)ᴴ) * NormedSpace.exp ((t - u) • Kᴴ)) *ᵥ x)) u := by
    have hK_comm : Commute ((t - u) • Kᴴ) Kᴴ := (Commute.refl Kᴴ).smul_left (t - u)
    have h1 := hexp_entry K u
    have h2 (i j : s) :
        HasDerivAt (fun r : ℝ ↦ ρ r i j) ((Matrix.gklsGenerator H L (ρ u)) i j) u :=
      ({ toFun := fun M : Matrix s s ℂ ↦ M i j, map_add' := fun _ _ ↦ rfl,
         map_smul' := fun _ _ ↦ rfl,
         cont := continuous_apply_apply i j } : Matrix s s ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt
        u ((Matrix.hasDerivAt_superopExp (Matrix.gklsGenerator H L) ρ₀ u).congr_deriv
          (hℒ_comm u))
    have h3 (i j : s) : HasDerivAt (fun r : ℝ ↦ (NormedSpace.exp ((t - r) • Kᴴ)) i j)
        ((-(Kᴴ * NormedSpace.exp ((t - u) • Kᴴ))) i j) u := by
      simpa [hK_comm.exp_left.eq] using hexp_entry Kᴴ u i j
    have hsplit : Matrix.gklsGenerator H L (ρ u) =
        K * ρ u + ρ u * Kᴴ + ∑ k : ι, L k * ρ u * (L k)ᴴ := by
      rw [Matrix.gklsGenerator_apply]
      simp only [K, hK_adj, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Finset.sum_mul,
        Finset.mul_sum, Matrix.mul_assoc]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, neg_mul]
      have hsum : (-(1 / 2 : ℂ) * ∑ y : ι, ((L y)ᴴ * (L y * ρ u)) i j) +
          (-(1 / 2 : ℂ) * ∑ y : ι, (ρ u * ((L y)ᴴ * L y)) i j) +
          ∑ y : ι, (L y * (ρ u * (L y)ᴴ)) i j =
          ∑ y : ι, ((L y * (ρ u * (L y)ᴴ)) i j -
            (1 / 2 : ℂ) * (((L y)ᴴ * (L y * ρ u)) i j + (ρ u * ((L y)ᴴ * L y)) i j)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linear_combination -hsum
    have hg_entry : ∀ i j, HasDerivAt (fun r ↦ g r i j) ((NormedSpace.exp ((t - u) • K) *
        (∑ k : ι, L k * ρ u * (L k)ᴴ) * NormedSpace.exp ((t - u) • Kᴴ)) i j) u := by
      have hg' := hmul_entry (hmul_entry h1 h2) h3
      intro i j; refine (hg' i j).congr_deriv ?_; rw [hsplit]
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
        Matrix.add_apply, Matrix.neg_apply]
      ring
    have hsum : HasDerivAt (fun r : ℝ ↦ ∑ i : s, ∑ j : s, star (x i) * g r i j * x j)
        (∑ i : s, ∑ j : s, star (x i) * ((NormedSpace.exp ((t - u) • K) *
          (∑ k : ι, L k * ρ u * (L k)ᴴ) * NormedSpace.exp ((t - u) • Kᴴ)) i j) * x j) u :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        ((hg_entry i j).const_mul (star (x i))).mul_const (x j)
    have hraw : HasDerivAt (fun r : ℝ ↦ RCLike.re (∑ i : s, ∑ j : s, star (x i) * g r i j * x j))
        (RCLike.re (∑ i : s, ∑ j : s, star (x i) * ((NormedSpace.exp ((t - u) • K) *
          (∑ k : ι, L k * ρ u * (L k)ᴴ) * NormedSpace.exp ((t - u) • Kᴴ)) i j) * x j)) u :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hsum
    have heq_fn : (fun r ↦ RCLike.re (∑ i : s, ∑ j : s, star (x i) * g r i j * x j)) = h :=
      funext fun r ↦ by simp [h, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    exact (heq_fn ▸ hraw).congr_deriv (by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc])
  have hexp_adj (r : ℝ) : (NormedSpace.exp (r • K))ᴴ = NormedSpace.exp (r • Kᴴ) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial]
  have hmono : MonotoneOn h (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun u _ ↦ (hh_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hh_deriv u).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    have hu_mem : u ∈ Set.Icc 0 t := interior_subset hu
    rw [(hh_deriv u).deriv]
    have hsum_psd : (∑ k : ι, L k * ρ u * (L k)ᴴ).PosSemidef :=
      Finset.sum_induction _ (fun M : Matrix s s ℂ ↦ M.PosSemidef)
        (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun k _ ↦
          (hρ_psd u hu_mem.1).mul_mul_conjTranspose_same (L k)
    have hconj_psd : (NormedSpace.exp ((t - u) • K) * (∑ k : ι, L k * ρ u * (L k)ᴴ) *
        NormedSpace.exp ((t - u) • Kᴴ)).PosSemidef := by
      rw [← hexp_adj (t - u)]; exact hsum_psd.mul_mul_conjTranspose_same _
    exact (hconj_psd.dotProduct_mulVec_nonneg x).1
  have h0_lt_ht : h 0 ≤ h t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have h0_pos : 0 < h 0 := by
    dsimp [h, g]; rw [sub_zero]
    have hunit : NormedSpace.exp (-t • Kᴴ) * NormedSpace.exp (t • Kᴴ) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ (by simp [Commute, SemiconjBy]), neg_smul,
        neg_add_cancel, NormedSpace.exp_zero]
    have hy0 : NormedSpace.exp (t • Kᴴ) *ᵥ x ≠ 0 := fun hz ↦ by
      have h1 := congrArg (fun v ↦ NormedSpace.exp (-t • Kᴴ) *ᵥ v) hz
      rw [Matrix.mulVec_mulVec, hunit, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact hx h1
    have hdot : star x ⬝ᵥ (NormedSpace.exp (t • K) * ρ 0 * NormedSpace.exp (t • Kᴴ)) *ᵥ x =
        star (NormedSpace.exp (t • Kᴴ) *ᵥ x) ⬝ᵥ ρ₀ *ᵥ (NormedSpace.exp (t • Kᴴ) *ᵥ x) := by
      have hρ0 : ρ 0 = ρ₀ := by simp [ρ, Matrix.superopExp_zero]
      rw [hρ0, ← hexp_adj t, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec]
      nth_rw 1 [← Matrix.conjTranspose_conjTranspose (NormedSpace.exp (t • K))]
      rw [Matrix.vecMul_conjTranspose, star_star]
    rw [hdot]; exact (Complex.pos_iff.mp (hρ₀.dotProduct_mulVec_pos hy0)).1
  have hgt : g t = Matrix.superopExp t (Matrix.gklsGenerator H L) ρ₀ := by
    simp [g, NormedSpace.exp_zero, ρ]
  have hre : 0 < RCLike.re (star x ⬝ᵥ
      (Matrix.superopExp t (Matrix.gklsGenerator H L) ρ₀) *ᵥ x) := hgt ▸ (h0_pos.trans_le h0_lt_ht)
  have him : (star x ⬝ᵥ (Matrix.superopExp t (Matrix.gklsGenerator H L) ρ₀) *ᵥ x).im = 0 :=
    Complex.conj_eq_iff_im.mp <| by
      conv_lhs => rw [← RCLike.star_def, Matrix.star_dotProduct, star_star, Matrix.star_mulVec,
        ← Matrix.dotProduct_mulVec, (hρ_herm t ht).eq]
  exact Complex.pos_iff.mpr ⟨by simpa [RCLike.re_eq_complex_re] using hre, him.symm⟩

/-- **Spohn's Entropy Production Formula (`main.tex`, ll. 614–618)**: along the GKLS semigroup
$\rho(t) = e^{t\mathcal{L}^\star}(\rho_0)$ starting from positive-definite $\rho_0$,
$\frac{d}{dt} S(\rho(t)) = -\mathrm{Re}\,\mathrm{tr}(\rho(t)\,\mathcal{L}(\ln \rho(t)))$
for every $t \ge 0$. -/
theorem hasDerivAt_vonNeumannEntropy_superopExp_gkls {s ι : Type*} [Fintype s] [DecidableEq s]
    [Fintype ι] {H : Matrix s s ℂ} (hH : H.IsHermitian) (L : ι → Matrix s s ℂ)
    {ρ₀ : Matrix s s ℂ} (hρ₀ : ρ₀.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun u : ℝ ↦ (Matrix.superopExp u (Matrix.gklsGenerator H L) ρ₀).vonNeumannEntropy)
      (-RCLike.re (Matrix.superopExp t (Matrix.gklsGenerator H L) ρ₀ *
        heisenbergGKLS H L (cfc Real.log
          (Matrix.superopExp t (Matrix.gklsGenerator H L) ρ₀))).trace) t := by
  let : NormedAlgebra ℝ (Matrix s s ℂ) := Matrix.l2OpNormedAlgebraReal
  let ℒ := Matrix.gklsGenerator H L
  let ρ : ℝ → Matrix s s ℂ := fun u ↦ Matrix.superopExp u ℒ ρ₀
  have hρ_herm (u : ℝ) : (ρ u).IsHermitian := by
    let T := LinearMap.toContinuousLinearMap ℒ
    have hT_herm (X : Matrix s s ℂ) : T (Xᴴ) = (T X)ᴴ := Matrix.gklsGenerator_conjTranspose hH L X
    have hpow_herm (k : ℕ) (X : Matrix s s ℂ) : (T ^ k) (Xᴴ) = ((T ^ k) X)ᴴ := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ']; exact (congrArg T ih).trans (hT_herm _)
    have hterm_herm (k : ℕ) : (((k.factorial : ℝ)⁻¹ • ((u • T) ^ k)) ρ₀).IsHermitian := by
      change ((((k.factorial : ℝ)⁻¹ • ((u • T) ^ k)) ρ₀)ᴴ) = _
      rw [smul_pow, smul_apply, smul_apply, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        star_trivial, star_trivial, ← hpow_herm k ρ₀, hρ₀.isHermitian.eq]
    have heval : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • ((u • T) ^ k)) ρ₀)
        (NormedSpace.exp (u • T) ρ₀) :=
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (u • T)).map
        ((ContinuousLinearMap.apply ℂ (Matrix s s ℂ) ρ₀).restrictScalars ℝ)
        ((ContinuousLinearMap.apply ℂ (Matrix s s ℂ) ρ₀).restrictScalars ℝ).continuous
    let conjCLM : Matrix s s ℂ →L[ℝ] Matrix s s ℂ :=
      { toFun := Matrix.conjTranspose, map_add' := Matrix.conjTranspose_add,
        map_smul' := fun r M ↦ by ext i j; simp [Complex.real_smul],
        cont := continuous_matrix fun i j ↦ continuous_star.comp (continuous_apply_apply j i) }
    have heval_conj := heval.map conjCLM conjCLM.continuous
    rw [show (conjCLM ∘ fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • ((u • T) ^ k)) ρ₀) =
        fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • ((u • T) ^ k)) ρ₀ from
      funext fun k ↦ (hterm_herm k).eq] at heval_conj
    exact heval_conj.unique heval
  have hρt_pd : (ρ t).PosDef := posDef_superopExp_gklsGenerator hH L hρ₀ ht
  have hderiv_ρ := Matrix.hasDerivAt_superopExp ℒ ρ₀ t
  have hderiv_F := (hasFDerivAt_vonNeumannEntropyHerm hρt_pd).comp_hasDerivAt t hderiv_ρ
  have heq : (fun u : ℝ ↦ (ρ u).vonNeumannEntropy) = fun u ↦ vonNeumannEntropyHerm (ρ u) :=
    funext fun u ↦ (vonNeumannEntropyHerm_of_isHermitian (hρ_herm u)).symm
  rw [heq]
  refine hderiv_F.congr_deriv ?_
  rw [← (hasFDerivAt_vonNeumannEntropyHerm hρt_pd).fderiv]
  have hℒ_comm : Matrix.superopExp t ℒ (ℒ ρ₀) = ℒ (ρ t) := by
    rw [Matrix.superopExp_def]
    exact congrArg (fun f : Matrix s s ℂ →L[ℂ] Matrix s s ℂ ↦ f ρ₀)
      ((Commute.refl (LinearMap.toContinuousLinearMap ℒ)).smul_left t).exp_left.eq
  have hℒ_herm : (ℒ (ρ t)).IsHermitian :=
    (Matrix.gklsGenerator_conjTranspose hH L (ρ t)).symm.trans (congrArg ℒ (hρ_herm t).eq)
  rw [hℒ_comm, fderiv_vonNeumannEntropyHerm_of_trace_zero hρt_pd hℒ_herm
    (Matrix.trace_gklsGenerator_apply H L (ρ t)),
    trace_mul_heisenbergGKLS H L (ρ t) (cfc Real.log (ρ t))]

end Section41Unconditional

end Papers.arxiv_2407_06378

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Rebecca Morrison and Estelle Basor, "Exact mean and covariance formulas after diagonal
   transformations of a multivariate normal", arXiv:2407.00240 (v1),
   https://arxiv.org/abs/2407.00240v1. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_00240.Defs
public import Papers.arxiv_2407_00240.FourierExamples
public import Papers.arxiv_2407_00240.FourierTransform
public import Papers.arxiv_2407_00240.GaussianHermiteTransform
public import Papers.arxiv_2407_00240.IntegralFormulas
public import Papers.arxiv_2407_00240.SeriesAndLaplace
public import Papers.arxiv_2407_00240.SmoothMoments
public import Papers.arxiv_2407_00240.SmoothSeries

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Sections 5, 6, and 7: Covariance Estimates, Glossary & Table 1, and Numerical Evaluations

This module formalizes the remaining sections of *Exact mean and covariance formulas after
diagonal transformations of a multivariate normal*:

1. **Section 5 (`\ref{sec:est}` — Estimating the covariance entries)**:
   * `transformedCovPair_smooth_taylor_remainder_bound`: smooth `O(\sigma_{ij}^3)` Taylor
     remainder bound
     `(1/6) |\sigma_{ij}|^3 C^2 M^6 e^{M^2(\sigma_{ii}+\sigma_{jj})/2} e^{\epsilon M^2}`
     (and with `\epsilon = \max(\sigma_{ii}, \sigma_{jj})`).
   * `transformedCovPair_fourier_remainder_bound`: `L^2` Fourier transform `O(\sigma_{ij}^3)`
     remainder bound
     `(2 N^2 / (\pi^2 \sqrt{\sigma_{ii} \sigma_{jj}} (1 - a)))` times
     `(|\sigma_{ij}| / \sqrt{\sigma_{ii} \sigma_{jj}})^3`.
   * `cauchy_pdf_fourier_pair`, `fourierFStar_cauchy_two`,
     `transformedCovPair_cauchy_quadratic_approx`: worked Cauchy example `f(x) = 1 / (1 + x^2)`.
2. **Section 6 (`\ref{sec:gloss}` — Glossary and Table `\ref{tab:t}`)**:
   * Glossary items (1)–(8): univariate mean, off-diagonal and diagonal covariance integrals,
     bilinearity (`+`, scalar multiplication), odd/even parity splitting, and Fourier integral.
   * All 14 rows of Table `\ref{tab:t}` (`\sin x`, `\cos x`, `\sin ax`, `\cos ax`, `\sinh ax`,
     `\cosh ax`, `e^x`, `e^{ax}`, `x^{2n}/(2n)!`, `x^{2n+1}/(2n+1)!`, Gaussian PDF, `\chi_{[-1,1]}`,
     `x \chi_{[-1,1]}`, and `\Phi(x)`).
3. **Section 7 (`\ref{sec:num}` — Exact symbolic evaluations for Tables `\ref{tab:tvn}` and
   `\ref{tab:bad}`)**:
   * Exact closed-form symbolic values at `\sigma_{ii} = \sigma_{jj} = 1` and `\sigma_{ij} = 1/4`
     for the specialized parameters in Tables 2 and 3.

## Formalization Notes

* Section 5 Example (line 782): `paper.tex` writes
  `A(z) = z^{-1} (1 - \pi(1+z)(2z)^{-1/2} e^{1/2} [1 - \Phi(1/\sqrt{2z})])`; integration by parts
  and completing the square yield
  `A(z) = z^{-2} (1 - (1+z) \sqrt{\pi/(2z)} e^{1/(2z)} [1 - \Phi(1/\sqrt{2z})])`.
* Section 6 Table 1 Row 11 (line 834): prints `(2\pi a)^{-1} e^{-x^2/(2a)}` (omitting the square
  root from Example `\ref{ex:gauss}`) and retains `b` in `\tau_{ij}` when `f_i = f_j`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial Real Filter
open scoped BigOperators FourierTransform Interval NNReal Topology

namespace Papers.arxiv_2407_00240

/-! ### 1. Section 5 (`\ref{sec:est}`): Covariance Entry Estimates -/

private lemma six_mul_factorial_le_factorial_add_three (k : ℕ) :
    6 * k.factorial ≤ (k + 3).factorial := by
  have h1 : (k + 3).factorial = (k + 3) * (k + 2) * (k + 1) * k.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    ring
  rw [h1]
  have h12 : 6 ≤ (k + 3) * (k + 2) := by nlinarith
  have hge : 6 ≤ (k + 3) * (k + 2) * (k + 1) := by nlinarith
  exact Nat.mul_le_mul_right k.factorial hge

/-- **Section 5, Theorem 5.1 (lines 735–750)**: for `f = f_i = f_j` satisfying `(\ref{der.est})`
with constants `C ≥ 0, M ≥ 0` and any `ε` with `|σ_{ij}| ≤ ε`,
`|τ_{ij} - (G_{1ij}(1/2) σ_{ij} + (1/2) G_{2ij}(1/2) σ_{ij}^2)| ≤`
`(1/6) |σ_{ij}|^3 C^2 M^6 e^{M^2(σ_{ii} + σ_{jj})/2} e^{ε M^2}`. -/
theorem transformedCovPair_smooth_taylor_remainder_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι)
    {f : ℝ → ℝ} {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hf : HasSmoothTaylor f C M) {ε : ℝ} (hε : |S i j| ≤ ε) :
    |transformedCovPair S i j f f -
        (smoothG 1 f f (S i i) (S j j) (1 / 2) * S i j +
          (1 / 2) * smoothG 2 f f (S i i) (S j j) (1 / 2) * S i j ^ 2)| ≤
      (1 / 6) * |S i j| ^ 3 * C ^ 2 * M ^ 6 *
        Real.exp (M ^ 2 * (S i i + S j j) / 2) * Real.exp (ε * M ^ 2) := by
  have hsum : Summable fun k : ℕ ↦
      smoothG (k + 1) f f (S i i) (S j j) (1 / 2) * S i j ^ (k + 1) /
        ((k + 1).factorial : ℝ) :=
    (summable_smoothG_mul_pow_div_factorial S i j
      hf.derivativeGrowth hf.derivativeGrowth).comp_injective (add_left_injective 1)
  have hsum2 : Summable fun k : ℕ ↦
      smoothG (k + 1 + 1) f f (S i i) (S j j) (1 / 2) * S i j ^ (k + 1 + 1) /
        ((k + 1 + 1).factorial : ℝ) :=
    hsum.comp_injective (add_left_injective 1)
  rw [transformedCovPair_eq_tsum_smoothG hS i j hf hf, hsum.tsum_eq_zero_add,
    hsum2.tsum_eq_zero_add]
  have h01 : smoothG (0 + 1) f f (S i i) (S j j) (1 / 2) * S i j ^ (0 + 1) /
        ((0 + 1).factorial : ℝ) +
      smoothG (0 + 1 + 1) f f (S i i) (S j j) (1 / 2) * S i j ^ (0 + 1 + 1) /
        ((0 + 1 + 1).factorial : ℝ) =
      smoothG 1 f f (S i i) (S j j) (1 / 2) * S i j +
        (1 / 2) * smoothG 2 f f (S i i) (S j j) (1 / 2) * S i j ^ 2 := by
    norm_num [Nat.factorial]
    ring
  rw [← add_assoc, h01, add_sub_cancel_left]
  have hii := hS.diag_nonneg (i := i)
  have hjj := hS.diag_nonneg (i := j)
  let B : ℝ := C ^ 2 * Real.exp (M ^ 2 * (S i i + S j j) / 2)
  have hB : 0 ≤ B := by
    have hCC : 0 ≤ C * C := mul_nonneg hC hC
    rw [← sq] at hCC
    exact mul_nonneg hCC (Real.exp_pos _).le
  have hdom : Summable fun k : ℕ ↦
      ((1 / 6) * |S i j| ^ 3 * B * M ^ 6) * ((|S i j| * M ^ 2) ^ k / (k.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (|S i j| * M ^ 2)).mul_left _
  have hterm_le : ∀ k : ℕ,
      ‖smoothG (k + 1 + 1 + 1) f f (S i i) (S j j) (1 / 2) * S i j ^ (k + 1 + 1 + 1) /
        ((k + 1 + 1 + 1).factorial : ℝ)‖ ≤
      ((1 / 6) * |S i j| ^ 3 * B * M ^ 6) * ((|S i j| * M ^ 2) ^ k / (k.factorial : ℝ)) := by
    intro k
    have hk3 : k + 1 + 1 + 1 = k + 3 := by omega
    rw [hk3, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    have hG_bd : |smoothG (k + 3) f f (S i i) (S j j) (1 / 2)| ≤ B * M ^ (2 * (k + 3)) := by
      have hG := abs_smoothG_le hf.derivativeGrowth hf.derivativeGrowth
        (k + 3) (S i i) (S j j) (1 / 2)
      rw [max_eq_left hM, abs_of_nonneg hii, abs_of_nonneg hjj,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)] at hG
      refine hG.trans_eq ?_
      dsimp only [B]
      rw [← sq, ← sq, ← pow_mul, mul_right_comm]
      congr 3
      ring
    have hfac_le : (6 : ℝ) * (k.factorial : ℝ) ≤ ((k + 3).factorial : ℝ) := by
      exact_mod_cast six_mul_factorial_le_factorial_add_three k
    have hdiv_le : |smoothG (k + 3) f f (S i i) (S j j) (1 / 2)| * |S i j| ^ (k + 3) /
        ((k + 3).factorial : ℝ) ≤
        (B * M ^ (2 * (k + 3))) * |S i j| ^ (k + 3) / (6 * (k.factorial : ℝ)) := by
      gcongr
    refine hdiv_le.trans_eq ?_
    have hpow_m : M ^ (2 * (k + 3)) = M ^ 6 * (M ^ 2) ^ k := by
      rw [show 2 * (k + 3) = 6 + 2 * k by ring, pow_add, pow_mul]
    have hpow_s : |S i j| ^ (k + 3) = |S i j| ^ 3 * |S i j| ^ k := by
      rw [show k + 3 = 3 + k by ring, pow_add]
    rw [hpow_m, hpow_s, mul_pow]
    ring
  have htsum_norm : ‖∑' k : ℕ, smoothG (k + 1 + 1 + 1) f f (S i i) (S j j) (1 / 2) *
        S i j ^ (k + 1 + 1 + 1) / ((k + 1 + 1 + 1).factorial : ℝ)‖ ≤
      ∑' k : ℕ, ((1 / 6) * |S i j| ^ 3 * B * M ^ 6) *
        ((|S i j| * M ^ 2) ^ k / (k.factorial : ℝ)) :=
    norm_tsum_le_tsum_norm (hdom.of_norm_bounded fun k ↦ by
      rw [Real.norm_eq_abs, abs_norm]; exact hterm_le k) |>.trans
      ((hdom.of_norm_bounded fun k ↦ by
        rw [Real.norm_eq_abs, abs_norm]; exact hterm_le k).tsum_mono hdom hterm_le)
  have hexp_tsum : (∑' k : ℕ, (|S i j| * M ^ 2) ^ k / (k.factorial : ℝ)) =
      Real.exp (|S i j| * M ^ 2) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [Real.norm_eq_abs, tsum_mul_left, hexp_tsum] at htsum_norm
  have hexp_le : Real.exp (|S i j| * M ^ 2) ≤ Real.exp (ε * M ^ 2) := by
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right hε (sq_nonneg M)
  calc |∑' k : ℕ, smoothG (k + 1 + 1 + 1) f f (S i i) (S j j) (1 / 2) *
          S i j ^ (k + 1 + 1 + 1) / ((k + 1 + 1 + 1).factorial : ℝ)|
      ≤ (1 / 6) * |S i j| ^ 3 * B * M ^ 6 * Real.exp (|S i j| * M ^ 2) := htsum_norm
    _ ≤ (1 / 6) * |S i j| ^ 3 * B * M ^ 6 * Real.exp (ε * M ^ 2) := by gcongr
    _ = (1 / 6) * |S i j| ^ 3 * C ^ 2 * M ^ 6 *
          Real.exp (M ^ 2 * (S i i + S j j) / 2) * Real.exp (ε * M ^ 2) := by
        dsimp only [B]; ring

/-- **Section 5, Theorem 5.1 default bound (lines 745–746)**: since `|σ_{ij}| ≤ max(σ_{ii}, σ_{jj})`
for any positive semidefinite covariance matrix `S`, the `O(σ_{ij}^3)` bound holds unconditionally
with `ε = max(σ_{ii}, σ_{jj})`. -/
theorem transformedCovPair_smooth_taylor_remainder_bound_max {ι : Type*}
    [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι)
    {f : ℝ → ℝ} {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hf : HasSmoothTaylor f C M) :
    |transformedCovPair S i j f f -
        (smoothG 1 f f (S i i) (S j j) (1 / 2) * S i j +
          (1 / 2) * smoothG 2 f f (S i i) (S j j) (1 / 2) * S i j ^ 2)| ≤
      (1 / 6) * |S i j| ^ 3 * C ^ 2 * M ^ 6 *
        Real.exp (M ^ 2 * (S i i + S j j) / 2) * Real.exp (max (S i i) (S j j) * M ^ 2) := by
  have hε : |S i j| ≤ max (S i i) (S j j) := by
    have hii := hS.diag_nonneg (i := i)
    have hjj := hS.diag_nonneg (i := j)
    have hdet : S i j ^ 2 ≤ S i i * S j j := by
      have hnn := (hS.submatrix ![i, j]).det_nonneg
      rw [Matrix.det_fin_two] at hnn
      simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hnn
      have hsymm : S j i = S i j := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hS.isHermitian i) j
      rw [hsymm] at hnn
      linarith
    rw [← sq_le_sq₀ (abs_nonneg _) (le_max_of_le_left hii), sq_abs]
    nlinarith [le_max_left (S i i) (S j j), le_max_right (S i i) (S j j)]
  exact transformedCovPair_smooth_taylor_remainder_bound hS i j hC hM hf hε

private lemma norm_fourierGStar_term_le {g : ℝ → ℂ} {N σii σjj : ℝ}
    (hN : 0 ≤ N) (hii : 0 < σii) (hjj : 0 < σjj)
    (hg_meas : AEStronglyMeasurable g volume) (hg_bd : ∀ y : ℝ, ‖g y‖ ≤ N)
    (σij : ℝ) (k : ℕ) :
    ‖fourierGStar (k + 1) g g σii σjj (1 / 2) * (σij : ℂ) ^ (k + 1) /
        ((k + 1).factorial : ℂ)‖ ≤
      (2 * N ^ 2 / (Real.pi ^ 2 * Real.sqrt σii * Real.sqrt σjj)) *
        (|σij| / (Real.sqrt σii * Real.sqrt σjj)) ^ (k + 1) := by
  have hF_bd : ∀ {v : ℝ}, 0 < v →
      ‖fourierFStar (k + 1) g (v * (1 / 2))‖ ≤
        (N / Real.pi) * Real.sqrt (2 * ((k + 1).factorial : ℝ)) *
          ((Real.sqrt v)⁻¹ * ((Real.sqrt v)⁻¹) ^ (k + 1)) := by
    intro v hv
    rw [fourierFStar_def, show v * (1 / 2) = v / 2 by ring, norm_mul, norm_mul,
      norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one]
    have hint := norm_integral_mul_pow_exp_neg_sq_le hN hv hg_meas hg_bd (k + 1)
    have hpow_v : v ^ (-((((k + 1 : ℕ) : ℝ) + 1) / 2)) =
        (Real.sqrt v)⁻¹ * ((Real.sqrt v)⁻¹) ^ (k + 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hv.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hv.le, ← Real.rpow_add hv]
      congr 1; ring
    rw [hpow_v] at hint
    calc (2 * Real.pi)⁻¹ *
          ‖∫ y : ℝ, g y * (y : ℂ) ^ (k + 1) * Complex.exp (-((y : ℂ) ^ 2 * ((v / 2 : ℝ) : ℂ)))‖
        ≤ (2 * Real.pi)⁻¹ * (2 * N * Real.sqrt (2 * ((k + 1).factorial : ℝ)) *
            ((Real.sqrt v)⁻¹ * ((Real.sqrt v)⁻¹) ^ (k + 1))) := by gcongr
      _ = (N / Real.pi) * Real.sqrt (2 * ((k + 1).factorial : ℝ)) *
            ((Real.sqrt v)⁻¹ * ((Real.sqrt v)⁻¹) ^ (k + 1)) := by
          field_simp [Real.pi_ne_zero]
  rw [fourierGStar_def, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_natCast]
  have hFi := hF_bd hii
  have hFj := hF_bd hjj
  have hsq_fac : Real.sqrt (2 * ((k + 1).factorial : ℝ)) *
      Real.sqrt (2 * ((k + 1).factorial : ℝ)) = 2 * ((k + 1).factorial : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hfac_ne : ((k + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
  calc ‖fourierFStar (k + 1) g (σii * (1 / 2))‖ * ‖fourierFStar (k + 1) g (σjj * (1 / 2))‖ *
        |σij| ^ (k + 1) / ((k + 1).factorial : ℝ)
      ≤ ((N / Real.pi) * Real.sqrt (2 * ((k + 1).factorial : ℝ)) *
            ((Real.sqrt σii)⁻¹ * ((Real.sqrt σii)⁻¹) ^ (k + 1))) *
          ((N / Real.pi) * Real.sqrt (2 * ((k + 1).factorial : ℝ)) *
            ((Real.sqrt σjj)⁻¹ * ((Real.sqrt σjj)⁻¹) ^ (k + 1))) *
          |σij| ^ (k + 1) / ((k + 1).factorial : ℝ) := by gcongr
    _ = (N ^ 2 / Real.pi ^ 2) *
          (Real.sqrt (2 * ((k + 1).factorial : ℝ)) * Real.sqrt (2 * ((k + 1).factorial : ℝ))) /
          ((k + 1).factorial : ℝ) * (Real.sqrt σii * Real.sqrt σjj)⁻¹ *
          (|σij| / (Real.sqrt σii * Real.sqrt σjj)) ^ (k + 1) := by
        rw [div_pow, mul_pow, mul_inv]; ring
    _ = (N ^ 2 / Real.pi ^ 2) * (2 * ((k + 1).factorial : ℝ)) / ((k + 1).factorial : ℝ) *
          (Real.sqrt σii * Real.sqrt σjj)⁻¹ *
          (|σij| / (Real.sqrt σii * Real.sqrt σjj)) ^ (k + 1) := by
        rw [hsq_fac]
    _ = (2 * N ^ 2 / (Real.pi ^ 2 * Real.sqrt σii * Real.sqrt σjj)) *
          (|σij| / (Real.sqrt σii * Real.sqrt σjj)) ^ (k + 1) := by
        field_simp [hfac_ne, Real.pi_ne_zero]

/-- **Section 5, Theorem 5.2 (lines 751–768)**: for `f ∈ L²(ℝ)` with `L²(ℝ)` inverse Fourier
transform `g` (`angularFourierL2 (hg.toLp g) = hf.toLp f`, with zero `L¹` assumption on `g` or `f`),
`‖g(y)‖ ≤ N`, and `|σ_{ij}| / (√σ_{ii} √σ_{jj}) ≤ a < 1`,
`|τ_{ij} - Re(G^*_{1ij}(1/2) σ_{ij} + (1/2) G^*_{2ij}(1/2) σ_{ij}^2)| ≤`
`(2 N^2 / (π^2 √σ_{ii} √σ_{jj} (1 - a))) (|σ_{ij}| / (√σ_{ii} √σ_{jj}))^3`. -/
theorem transformedCovPair_fourier_remainder_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι)
    (hii : 0 < S i i) (hjj : 0 < S j j)
    {f : ℝ → ℝ} {g : ℝ → ℂ}
    (hf : MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 volume) (hg : MemLp g 2 volume)
    (hfg : angularFourierL2 (hg.toLp g) = hf.toLp (fun x : ℝ ↦ (f x : ℂ)))
    {N : ℝ} (hN : 0 ≤ N) (hg_bd : ∀ y : ℝ, ‖g y‖ ≤ N)
    {a : ℝ} (ha_ge : |S i j| / (Real.sqrt (S i i) * Real.sqrt (S j j)) ≤ a) (ha_lt : a < 1) :
    |transformedCovPair S i j f f -
        (fourierGStar 1 g g (S i i) (S j j) (1 / 2) * (S i j : ℂ) +
          (1 / 2 : ℂ) * fourierGStar 2 g g (S i i) (S j j) (1 / 2) * (S i j : ℂ) ^ 2).re| ≤
      (2 * N ^ 2 / (Real.pi ^ 2 * Real.sqrt (S i i) * Real.sqrt (S j j) * (1 - a))) *
        (|S i j| / (Real.sqrt (S i i) * Real.sqrt (S j j))) ^ 3 := by
  let r : ℝ := |S i j| / (Real.sqrt (S i i) * Real.sqrt (S j j))
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := lt_of_le_of_lt ha_ge ha_lt
  have hdet : 0 < S i i * S j j - S i j ^ 2 := by
    have h1 : |S i j| < Real.sqrt (S i i) * Real.sqrt (S j j) := by
      rwa [div_lt_one (by positivity)] at hr_lt
    have h2 : S i j ^ 2 < (Real.sqrt (S i i) * Real.sqrt (S j j)) ^ 2 := by
      rw [← sq_abs]
      exact pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
    rw [mul_pow, Real.sq_sqrt hii.le, Real.sq_sqrt hjj.le] at h2
    linarith
  have hft := transformedCovPair_eq_tsum_fourierGStar hS hdet hf hf hg hg hfg hfg
    hN hN hg_bd hg_bd
  let C : ℝ := 2 * N ^ 2 / (Real.pi ^ 2 * Real.sqrt (S i i) * Real.sqrt (S j j))
  have hC : 0 ≤ C := by positivity
  let term : ℕ → ℂ := fun k ↦
    fourierGStar (k + 1) g g (S i i) (S j j) (1 / 2) * (S i j : ℂ) ^ (k + 1) /
      ((k + 1).factorial : ℂ)
  have hsum : Summable term := by
    have hdom : Summable fun k : ℕ ↦ C * r ^ (k + 1) :=
      ((summable_geometric_of_lt_one hr_nn hr_lt).comp_injective
        (add_left_injective 1)).mul_left C
    refine hdom.of_norm_bounded fun k ↦ ?_
    simpa [term, C, r] using norm_fourierGStar_term_le hN hii hjj
      hg.aestronglyMeasurable hg_bd (S i j) k
  have hsum2 : Summable fun k : ℕ ↦ term (k + 1) :=
    hsum.comp_injective (add_left_injective 1)
  rw [← Complex.ofReal_re (transformedCovPair S i j f f), hft,
    hsum.tsum_eq_zero_add, hsum2.tsum_eq_zero_add, Complex.add_re, Complex.add_re]
  have h01 : (term 0).re + (term (0 + 1)).re =
      (fourierGStar 1 g g (S i i) (S j j) (1 / 2) * (S i j : ℂ) +
        (1 / 2 : ℂ) * fourierGStar 2 g g (S i i) (S j j) (1 / 2) * (S i j : ℂ) ^ 2).re := by
    rw [← Complex.add_re]
    congr 1
    dsimp only [term]
    norm_num [Nat.factorial]
    ring
  rw [← add_assoc, h01, add_sub_cancel_left]
  have htail_dom : Summable fun k : ℕ ↦ (C * r ^ 3) * r ^ k :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left (C * r ^ 3)
  have htail_le : ∀ k : ℕ, ‖term (k + 1 + 1)‖ ≤ (C * r ^ 3) * r ^ k := fun k ↦ by
    have hk3 : k + 1 + 1 + 1 = k + 3 := by omega
    have hnb := norm_fourierGStar_term_le hN hii hjj hg.aestronglyMeasurable hg_bd
      (S i j) (k + 1 + 1)
    dsimp only [term]
    rw [hk3] at hnb ⊢
    refine hnb.trans_eq ?_
    dsimp only [C, r]
    rw [show k + 3 = 3 + k by ring, pow_add]
    ring
  have hnorm_tail : ‖∑' k : ℕ, term (k + 1 + 1)‖ ≤ (C * r ^ 3) * (1 - r)⁻¹ := by
    calc ‖∑' k : ℕ, term (k + 1 + 1)‖
        ≤ ∑' k : ℕ, ‖term (k + 1 + 1)‖ := norm_tsum_le_tsum_norm (htail_dom.of_norm_bounded
            fun k ↦ by rw [Real.norm_eq_abs, abs_norm]; exact htail_le k)
      _ ≤ ∑' k : ℕ, (C * r ^ 3) * r ^ k :=
          (htail_dom.of_norm_bounded fun k ↦ by
            rw [Real.norm_eq_abs, abs_norm]; exact htail_le k).tsum_mono htail_dom htail_le
      _ = (C * r ^ 3) * (1 - r)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt]
  have hre_le : |(∑' k : ℕ, term (k + 1 + 1)).re| ≤ ‖∑' k : ℕ, term (k + 1 + 1)‖ :=
    Complex.abs_re_le_norm _
  have hinv_le : (1 - r)⁻¹ ≤ (1 - a)⁻¹ :=
    inv_anti₀ (sub_pos.mpr ha_lt) (sub_le_sub_left ha_ge 1)
  calc |(∑' k : ℕ, term (k + 1 + 1)).re|
      ≤ (C * r ^ 3) * (1 - r)⁻¹ := hre_le.trans hnorm_tail
    _ ≤ (C * r ^ 3) * (1 - a)⁻¹ := by gcongr
    _ = (2 * N ^ 2 / (Real.pi ^ 2 * Real.sqrt (S i i) * Real.sqrt (S j j) * (1 - a))) *
          r ^ 3 := by
        dsimp only [C]
        have ha_ne : 1 - a ≠ 0 := (sub_pos.mpr ha_lt).ne'
        have hden : Real.pi ^ 2 * Real.sqrt (S i i) * Real.sqrt (S j j) ≠ 0 := by positivity
        field_simp [ha_ne, hden]

private lemma integrable_exp_neg_abs : Integrable (fun y : ℝ ↦ Real.exp (-|y|)) volume := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic zero_lt_one 0).congr_fun (fun y hy ↦ ?_) measurableSet_Iic
    dsimp only; rw [abs_of_nonpos hy]; ring_nf
  · refine (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun
      (fun y hy ↦ ?_) measurableSet_Ioi
    dsimp only; rw [abs_of_pos hy]; ring_nf

/-- **Section 5 Example (lines 772–773)**: `f(x) = 1 / (1 + x^2)` is the scaled angular Fourier
transform of `g(y) = π exp(-|y|)`. -/
theorem cauchy_pdf_fourier_pair (x : ℝ) :
    angularFourierScaled (fun y : ℝ ↦ ((Real.pi * Real.exp (-|y|) : ℝ) : ℂ)) x =
      (((1 + x ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [angularFourierScaled_apply]
  have hint_split : (∫ y : ℝ, ((Real.pi * Real.exp (-|y|) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ))) =
      (Real.pi : ℂ) *
        ((∫ y in Set.Ioi (0 : ℝ), Complex.exp (-((1 + Complex.I * (x : ℂ)) * (y : ℂ)))) +
          ∫ y in Set.Iic (0 : ℝ), Complex.exp (((1 - Complex.I * (x : ℂ)) * (y : ℂ)))) := by
    have hpull : (∫ y : ℝ, ((Real.pi * Real.exp (-|y|) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ))) =
        (Real.pi : ℂ) * ∫ y : ℝ, Complex.exp (-((|y| : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      push_cast; ring
    rw [hpull]
    congr 1
    have hint_all : Integrable (fun y : ℝ ↦ Complex.exp (-((|y| : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ))) volume := by
      refine integrable_exp_neg_abs.mono' (by fun_prop) (.of_forall fun y ↦ ?_)
      have hexp : ‖Complex.exp (-Complex.I * (x : ℂ) * (y : ℂ))‖ = 1 := by
        rw [show -Complex.I * (x : ℂ) * (y : ℂ) = ((-(x * y) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hexp, mul_one, Complex.norm_exp]
      have hre : (-((|y| : ℝ) : ℂ)).re = -|y| := by simp
      rw [hre]
    rw [← setIntegral_univ, ← Set.Ioi_union_Iic (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl).symm measurableSet_Iic
        hint_all.integrableOn hint_all.integrableOn]
    congr 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [abs_of_pos hy, ← Complex.exp_add]
      congr 1; ring
    · refine setIntegral_congr_fun measurableSet_Iic fun y hy ↦ ?_
      rw [abs_of_nonpos hy, ← Complex.exp_add]
      congr 1; push_cast; ring
  have hpos : (∫ y in Set.Ioi (0 : ℝ), Complex.exp (-((1 + Complex.I * (x : ℂ)) * (y : ℂ)))) =
      (1 + Complex.I * (x : ℂ))⁻¹ := by
    have hre : (-(1 + Complex.I * (x : ℂ))).re < 0 := by simp
    have hint := integral_exp_mul_complex_Ioi hre 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div] at hint
    simpa only [neg_mul] using hint
  have hneg : (∫ y in Set.Iic (0 : ℝ), Complex.exp (((1 - Complex.I * (x : ℂ)) * (y : ℂ)))) =
      (1 - Complex.I * (x : ℂ))⁻¹ := by
    have hre : 0 < (1 - Complex.I * (x : ℂ)).re := by simp
    have hint := integral_exp_mul_complex_Iic hre 0
    simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_div] using hint
  rw [hint_split, hpos, hneg]
  have h1 : (1 + Complex.I * (x : ℂ)) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h2 : (1 - Complex.I * (x : ℂ)) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h3 : (1 + (x : ℂ) ^ 2) ≠ 0 := by
    have : (1 + Complex.I * (x : ℂ)) * (1 - Complex.I * (x : ℂ)) = 1 + (x : ℂ) ^ 2 := by
      calc (1 + Complex.I * (x : ℂ)) * (1 - Complex.I * (x : ℂ))
          = 1 - Complex.I ^ 2 * (x : ℂ) ^ 2 := by ring
        _ = 1 + (x : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    rw [← this]; exact mul_ne_zero h1 h2
  push_cast
  field_simp [Real.pi_ne_zero, h1, h2, h3]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Section 5 Example (corrected line 782)**: for `g(y) = π exp(-|y|)` and `z > 0`,
`F^*_2(g)(z / 2) = z^{-2} (1 - (1 + z) √(π / (2 z)) e^{1 / (2 z)} (1 - erf(1 / √(2 z))))`. -/
theorem fourierFStar_cauchy_two {z : ℝ} (hz : 0 < z) :
    fourierFStar 2 (fun y : ℝ ↦ ((Real.pi * Real.exp (-|y|) : ℝ) : ℂ)) (z / 2) =
      (((1 / z ^ 2 * (1 - (1 + z) * Real.sqrt (Real.pi / (2 * z)) * Real.exp (1 / (2 * z)) *
        (1 - TauCeti.Real.erf (1 / Real.sqrt (2 * z)))) : ℝ) : ℂ)) := by
  rw [fourierFStar_def]
  have hpt : (fun y : ℝ ↦ ((Real.pi * Real.exp (-|y|) : ℝ) : ℂ) * (y : ℂ) ^ 2 *
        Complex.exp (-((y : ℂ) ^ 2 * ((z / 2 : ℝ) : ℂ)))) =
      fun y : ℝ ↦ ((Real.pi * (y ^ 2 * Real.exp (-|y| - z / 2 * y ^ 2)) : ℝ) : ℂ) := by
    ext y
    push_cast
    calc (Real.pi : ℂ) * Complex.exp (-((|y| : ℝ) : ℂ)) *
          (y : ℂ) ^ 2 * Complex.exp (-((y : ℂ) ^ 2 * ((z : ℂ) / 2)))
        = (Real.pi : ℂ) * ((y : ℂ) ^ 2 *
            (Complex.exp (-((|y| : ℝ) : ℂ)) * Complex.exp (-((y : ℂ) ^ 2 * ((z : ℂ) / 2))))) := by
          ring
      _ = (Real.pi : ℂ) * ((y : ℂ) ^ 2 *
            Complex.exp (-((|y| : ℝ) : ℂ) - (z : ℂ) / 2 * (y : ℂ) ^ 2)) := by
          rw [← Complex.exp_add]
          congr 3; ring
  rw [hpt]
  change (2 * (Real.pi : ℂ))⁻¹ * (-Complex.I) ^ 2 *
      ∫ y : ℝ, RCLike.ofReal (Real.pi * (y ^ 2 * Real.exp (-|y| - z / 2 * y ^ 2))) = _
  rw [integral_ofReal, RCLike.ofReal_eq_complex_ofReal, integral_const_mul]
  have hi2 : (-Complex.I) ^ 2 = (-1 : ℂ) := by
    calc (-Complex.I) ^ 2 = Complex.I ^ 2 := by ring
      _ = -1 := Complex.I_sq
  rw [hi2]
  have hpref : (2 * (Real.pi : ℂ))⁻¹ * (-1 : ℂ) *
        ((Real.pi * ∫ y : ℝ, y ^ 2 * Real.exp (-|y| - z / 2 * y ^ 2) : ℝ) : ℂ) =
      -((1 / 2 * ∫ y : ℝ, y ^ 2 * Real.exp (-|y| - z / 2 * y ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    set J : ℂ := ((∫ y : ℝ, y ^ 2 * Real.exp (-|y| - z / 2 * y ^ 2) : ℝ) : ℂ)
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [hpref, ← Complex.ofReal_neg]
  congr 1
  -- Reduce symmetric integral on `ℝ` to `2 * ∫_{y > 0} y^2 exp(-y - z/2 y^2) dy`
  let I : ℕ → ℝ := fun k ↦ ∫ y in Set.Ioi (0 : ℝ), y ^ k * Real.exp (-y - z / 2 * y ^ 2)
  have hI_int : ∀ k : ℕ, IntegrableOn (fun y : ℝ ↦ y ^ k * Real.exp (-y - z / 2 * y ^ 2))
      (Set.Ioi 0) volume := fun k ↦ by
    have hdom : Integrable (fun y : ℝ ↦ |y| ^ k * Real.exp (-(z / 2 * y ^ 2))) volume := by
      have h := (_root_.integrable_rpow_mul_exp_neg_mul_sq (half_pos hz)
        (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1 : ℝ) < (k : ℝ))).norm
      refine h.congr (.of_forall fun y ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, Real.rpow_natCast, abs_pow, abs_of_pos (Real.exp_pos _)]
      ring_nf
    refine hdom.integrableOn.mono' (by fun_prop) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with y (hy : 0 < y)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    gcongr
    linarith
  have hsymm_int : (1 / 2 * ∫ y : ℝ, y ^ 2 * Real.exp (-|y| - z / 2 * y ^ 2)) = I 2 := by
    have hall : Integrable (fun y : ℝ ↦ y ^ 2 * Real.exp (-|y| - z / 2 * y ^ 2)) volume := by
      have hdom : Integrable (fun y : ℝ ↦ |y| ^ (2 : ℕ) * Real.exp (-(z / 2 * y ^ 2))) volume := by
        simpa [Real.rpow_natCast] using
          (_root_.integrable_rpow_mul_exp_neg_mul_sq (half_pos hz)
            (show (-1 : ℝ) < (2 : ℝ) by norm_num))
      refine hdom.mono' (by fun_prop) (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      gcongr
      linarith [abs_nonneg y]
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hall.integrableOn hall.integrableOn]
    have hneg_side : (∫ y in Set.Iic (0 : ℝ), y ^ 2 * Real.exp (-|y| - z / 2 * y ^ 2)) = I 2 := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : ((Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic (0 : ℝ)) = Set.Ici (0 : ℝ) := by ext y; simp
      rw [← hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun y : ℝ ↦ y ^ 2 * Real.exp (-|y| - z / 2 * y ^ 2)) (Set.Iic 0),
        hpre, integral_Ici_eq_integral_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      rw [abs_neg, abs_of_pos hy]; ring_nf
    have hpos_side : (∫ y in Set.Ioi (0 : ℝ), y ^ 2 * Real.exp (-|y| - z / 2 * y ^ 2)) = I 2 := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      rw [abs_of_pos hy]
    rw [hneg_side, hpos_side]
    ring
  rw [hsymm_int]
  -- Integration by parts on `(0, ∞)` for `I 0`, `I 1`, `I 2`
  have hrel1 : I 0 + z * I 1 = 1 := by
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
      (f := fun y : ℝ ↦ -Real.exp (-y - z / 2 * y ^ 2))
      (f' := fun y : ℝ ↦ (1 + z * y) * Real.exp (-y - z / 2 * y ^ 2))
      (a := 0) (m := 0)
      (by fun_prop)
      (fun y _ ↦ by
        have hp : HasDerivAt (fun t : ℝ ↦ -t - z / 2 * t ^ 2) (-1 - z * y) y := by
          refine ((hasDerivAt_id y).neg.sub
            ((hasDerivAt_pow 2 y).const_mul (z / 2))).congr_deriv ?_
          norm_num; ring
        exact hp.exp.neg.congr_deriv (by ring))
      (((hI_int 0).const_mul 1).add ((hI_int 1).const_mul z) |>.congr
        (.of_forall fun y ↦ by simp only [Pi.add_apply]; ring))
      (by
        have hlim : Tendsto (fun y : ℝ ↦ -y - z / 2 * y ^ 2) atTop atBot := by
          refine tendsto_atTop_atBot.mpr fun b ↦ ⟨max 0 (-b), fun y hy ↦ ?_⟩
          have hy0 : 0 ≤ y := le_trans (le_max_left _ _) hy
          have hyb : -b ≤ y := le_trans (le_max_right _ _) hy
          nlinarith [sq_nonneg y]
        simpa using (Real.tendsto_exp_atBot.comp hlim).neg)
    simp only [neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_self, Real.exp_zero, zero_sub, neg_neg] at hftc
    have hsplit : (∫ y in Set.Ioi (0 : ℝ), (1 + z * y) * Real.exp (-y - z / 2 * y ^ 2)) =
        I 0 + z * I 1 := by
      have hpt : (fun y : ℝ ↦ (1 + z * y) * Real.exp (-y - z / 2 * y ^ 2)) =
          fun y : ℝ ↦ y ^ 0 * Real.exp (-y - z / 2 * y ^ 2) +
            z * (y ^ 1 * Real.exp (-y - z / 2 * y ^ 2)) := by ext y; ring
      rw [hpt, integral_add (hI_int 0) ((hI_int 1).const_mul z), integral_const_mul]
    linarith
  have hrel2 : -I 0 + I 1 + z * I 2 = 0 := by
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
      (f := fun y : ℝ ↦ -y * Real.exp (-y - z / 2 * y ^ 2))
      (f' := fun y : ℝ ↦ (-1 + y + z * y ^ 2) * Real.exp (-y - z / 2 * y ^ 2))
      (a := 0) (m := 0)
      (by fun_prop)
      (fun y _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) y := (hasDerivAt_id y).neg
        have hp : HasDerivAt (fun t : ℝ ↦ -t - z / 2 * t ^ 2) (-1 - z * y) y := by
          refine ((hasDerivAt_id y).neg.sub
            ((hasDerivAt_pow 2 y).const_mul (z / 2))).congr_deriv ?_
          norm_num; ring
        exact (h1.mul hp.exp).congr_deriv (by ring))
      ((((hI_int 0).const_mul (-1)).add (hI_int 1)).add ((hI_int 2).const_mul z) |>.congr
        (.of_forall fun y ↦ by simp only [Pi.add_apply]; ring))
      (by
        have hdom : Tendsto (fun y : ℝ ↦ y * Real.exp (-y)) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((eventually_ge_atTop (0 : ℝ)).mono fun y hy ↦ ?_) hdom)
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hy, abs_of_pos (Real.exp_pos _)]
        gcongr
        nlinarith [sq_nonneg y])
    simp only [neg_zero, zero_mul, sub_self, zero_sub] at hftc
    have hsplit : (∫ y in Set.Ioi (0 : ℝ), (-1 + y + z * y ^ 2) * Real.exp (-y - z / 2 * y ^ 2)) =
        -I 0 + I 1 + z * I 2 := by
      have hpt : (fun y : ℝ ↦ (-1 + y + z * y ^ 2) * Real.exp (-y - z / 2 * y ^ 2)) =
          fun y : ℝ ↦ (-1 : ℝ) * (y ^ 0 * Real.exp (-y - z / 2 * y ^ 2)) +
            y ^ 1 * Real.exp (-y - z / 2 * y ^ 2) +
            z * (y ^ 2 * Real.exp (-y - z / 2 * y ^ 2)) := by ext y; ring
      rw [hpt,
        integral_add
          (f := fun y : ℝ ↦ (-1 : ℝ) * (y ^ 0 * Real.exp (-y - z / 2 * y ^ 2)) +
            y ^ 1 * Real.exp (-y - z / 2 * y ^ 2))
          (g := fun y : ℝ ↦ z * (y ^ 2 * Real.exp (-y - z / 2 * y ^ 2)))
          (((hI_int 0).const_mul (-1)).add (hI_int 1)) ((hI_int 2).const_mul z),
        integral_add
          (f := fun y : ℝ ↦ (-1 : ℝ) * (y ^ 0 * Real.exp (-y - z / 2 * y ^ 2)))
          (g := fun y : ℝ ↦ y ^ 1 * Real.exp (-y - z / 2 * y ^ 2))
          ((hI_int 0).const_mul (-1)) (hI_int 1),
        integral_const_mul, integral_const_mul]
      dsimp only [I]
      ring
    linarith
  have hI0 : I 0 = Real.sqrt (Real.pi / (2 * z)) * Real.exp (1 / (2 * z)) *
      (1 - TauCeti.Real.erf (1 / Real.sqrt (2 * z))) := by
    let v : ℝ≥0 := (1 / z).toNNReal
    have hv_val : (v : ℝ) = 1 / z := Real.coe_toNNReal _ (by positivity)
    have hv_ne : v ≠ 0 := by
      intro h
      have h0 : (v : ℝ) = 0 := congrArg NNReal.toReal h
      rw [hv_val] at h0
      exact (div_ne_zero one_ne_zero hz.ne') h0
    let m : ℝ := -(1 / z)
    have hpt : (fun y : ℝ ↦ y ^ 0 * Real.exp (-y - z / 2 * y ^ 2)) =
        fun y : ℝ ↦ (Real.sqrt (2 * Real.pi / z) * Real.exp (1 / (2 * z))) *
          ProbabilityTheory.gaussianPDFReal m v y := by
      ext y
      rw [ProbabilityTheory.gaussianPDFReal_def, hv_val]
      dsimp only [m]
      have hsq_eq : Real.sqrt (2 * Real.pi / z) * (Real.sqrt (2 * Real.pi * (1 / z)))⁻¹ = 1 := by
        rw [show 2 * Real.pi * (1 / z) = 2 * Real.pi / z by ring,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
      have hexp_eq : 1 / (2 * z) + -(y - -(1 / z)) ^ 2 / (2 * (1 / z)) =
          -y - z / 2 * y ^ 2 := by
        field_simp [hz.ne']
        ring
      calc y ^ 0 * Real.exp (-y - z / 2 * y ^ 2)
          = 1 * Real.exp (1 / (2 * z) + -(y - -(1 / z)) ^ 2 / (2 * (1 / z))) := by
              rw [pow_zero, hexp_eq]
        _ = (Real.sqrt (2 * Real.pi / z) * (Real.sqrt (2 * Real.pi * (1 / z)))⁻¹) *
              (Real.exp (1 / (2 * z)) * Real.exp (-(y - -(1 / z)) ^ 2 / (2 * (1 / z)))) := by
              rw [hsq_eq, Real.exp_add]
        _ = _ := by ring
    have hI0_eq : I 0 = (Real.sqrt (2 * Real.pi / z) * Real.exp (1 / (2 * z))) *
        cdf (gaussianReal 0 1) ((m - 0) / Real.sqrt (v : ℝ)) := by
      dsimp only [I]
      rw [hpt, integral_const_mul,
        TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf m hv_ne 0]
    have harg : (m - 0) / Real.sqrt (v : ℝ) = -(1 / Real.sqrt z) := by
      rw [hv_val]
      dsimp only [m]
      have hsq_z : Real.sqrt (1 / z) = (Real.sqrt z)⁻¹ := by
        rw [one_div, Real.sqrt_inv]
      rw [sub_zero, hsq_z, div_inv_eq_mul]
      have hsq_sq : z = Real.sqrt z * Real.sqrt z := (Real.mul_self_sqrt hz.le).symm
      have hsq_ne : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
      calc -(1 / z) * Real.sqrt z
          = -(1 / (Real.sqrt z * Real.sqrt z)) * Real.sqrt z := by nth_rw 1 [hsq_sq]
        _ = -(1 / Real.sqrt z) := by field_simp [hsq_ne]
    have hcdf : cdf (gaussianReal 0 1) ((m - 0) / Real.sqrt (v : ℝ)) =
        (1 - TauCeti.Real.erf (1 / Real.sqrt (2 * z))) / 2 := by
      rw [harg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
        TauCeti.Probability.cdf_gaussianReal_zero_one]
      have hdiv_sq : (1 / Real.sqrt z) / Real.sqrt 2 = 1 / Real.sqrt (2 * z) := by
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2) z]
        field_simp [(Real.sqrt_pos.mpr hz).ne', (Real.sqrt_pos.mpr two_pos).ne']
      rw [hdiv_sq]
      ring
    have hsqrt_rel : Real.sqrt (2 * Real.pi / z) *
        ((1 - TauCeti.Real.erf (1 / Real.sqrt (2 * z))) / 2) =
        Real.sqrt (Real.pi / (2 * z)) * (1 - TauCeti.Real.erf (1 / Real.sqrt (2 * z))) := by
      have h4 : Real.sqrt (2 * Real.pi / z) = 2 * Real.sqrt (Real.pi / (2 * z)) := by
        rw [show 2 * Real.pi / z = 4 * (Real.pi / (2 * z)) by ring,
          Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [h4]; ring
    rw [hI0_eq, hcdf]
    calc Real.sqrt (2 * Real.pi / z) * Real.exp (1 / (2 * z)) *
          ((1 - TauCeti.Real.erf (1 / Real.sqrt (2 * z))) / 2)
        = (Real.sqrt (2 * Real.pi / z) *
            ((1 - TauCeti.Real.erf (1 / Real.sqrt (2 * z))) / 2)) * Real.exp (1 / (2 * z)) := by
          ring
      _ = Real.sqrt (Real.pi / (2 * z)) * Real.exp (1 / (2 * z)) *
            (1 - TauCeti.Real.erf (1 / Real.sqrt (2 * z))) := by
          rw [hsqrt_rel]; ring
  have hI2 : I 2 = -(1 / z ^ 2 * (1 - (1 + z) * I 0)) := by
    have helim : z ^ 2 * I 2 = -(1 - (1 + z) * I 0) := by
      linear_combination z * hrel2 - hrel1
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz.ne'
    calc I 2 = (z ^ 2 * I 2) / z ^ 2 := by field_simp [hz2]
      _ = -(1 - (1 + z) * I 0) / z ^ 2 := by rw [helim]
      _ = -(1 / z ^ 2 * (1 - (1 + z) * I 0)) := by ring
  rw [hI2, hI0, neg_neg, ← mul_assoc, ← mul_assoc]

/-- **Section 5 Example (`paper.tex`, line 774)**: exact 2D Fourier-Gaussian integral
representation for `f(x) = (1 + x ^ 2)⁻¹`:
`τ_{ij} = (1 / 4) ∬ e^{-|y|} e^{-|z|} (e^{-y z σ_{ij}} - 1)`
`· e^{-(y^2 σ_{ii} + z^2 σ_{jj})/2} dy dz`. -/
theorem transformedCovPair_cauchy_eq_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    transformedCovPair S i j (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) =
      (1 / 4) * ∫ p : ℝ × ℝ,
        Real.exp (-|p.1|) * Real.exp (-|p.2|) *
          (Real.exp (-(p.1 * p.2 * S i j)) - 1) *
          Real.exp (-((p.1 ^ 2 * S i i + p.2 ^ 2 * S j j) / 2)) := by
  let g : ℝ → ℂ := fun y : ℝ ↦ ((Real.pi * Real.exp (-|y|) : ℝ) : ℂ)
  have hg_int : Integrable g volume := (integrable_exp_neg_abs.const_mul Real.pi).ofReal
  have hc := transformedCovPair_eq_fourier_integral_of_integrable hS i j hg_int hg_int
    cauchy_pdf_fourier_pair cauchy_pdf_fourier_pair
  set J : ℝ := ∫ p : ℝ × ℝ,
    Real.exp (-|p.1|) * Real.exp (-|p.2|) *
      (Real.exp (-(p.1 * p.2 * S i j)) - 1) *
      Real.exp (-((p.1 ^ 2 * S i i + p.2 ^ 2 * S j j) / 2))
  have hrew : (∫ p : ℝ × ℝ, g p.1 * g p.2 *
        (Complex.exp (-((p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ))) - 1) *
        Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2))) =
      (Real.pi : ℂ) ^ 2 * (J : ℂ) := by
    dsimp only [J]
    rw [← RCLike.ofReal_eq_complex_ofReal, ← integral_ofReal, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only [g, RCLike.ofReal_eq_complex_ofReal]
    have he1 : Complex.exp (-((p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ))) =
        ((Real.exp (-(p.1 * p.2 * S i j)) : ℝ) : ℂ) := by
      have hc1 : -((p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ)) =
          ((-(p.1 * p.2 * S i j) : ℝ) : ℂ) := by push_cast; ring
      rw [hc1, Complex.ofReal_exp]
    have he2 : Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) +
          (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)) =
        ((Real.exp (-((p.1 ^ 2 * S i i + p.2 ^ 2 * S j j) / 2)) : ℝ) : ℂ) := by
      have hc2 : -(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2) =
          ((-((p.1 ^ 2 * S i i + p.2 ^ 2 * S j j) / 2) : ℝ) : ℂ) := by push_cast; ring
      rw [hc2, Complex.ofReal_exp]
    rw [he1, he2]
    push_cast
    ring
  rw [hrew] at hc
  apply Complex.ofReal_inj.mp
  rw [hc]
  push_cast
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi_ne]

/-- Auxiliary `A(z)` coefficient for the Cauchy transform `f(x) = (1 + x^2)⁻¹`
(Section 5 Example, corrected line 782). -/
def cauchyFStarCoeff (z : ℝ) : ℝ :=
  1 / z ^ 2 * (1 - (1 + z) * Real.sqrt (Real.pi / (2 * z)) * Real.exp (1 / (2 * z)) *
    (1 - TauCeti.Real.erf (1 / Real.sqrt (2 * z))))

theorem cauchyFStarCoeff_def (z : ℝ) :
    cauchyFStarCoeff z =
      1 / z ^ 2 * (1 - (1 + z) * Real.sqrt (Real.pi / (2 * z)) * Real.exp (1 / (2 * z)) *
        (1 - TauCeti.Real.erf (1 / Real.sqrt (2 * z)))) := rfl

/-- **Section 5 Example (lines 772–784)**: quadratic `O(σ_{ij}^3)` covariance approximation for
`f(x) = (1 + x^2)⁻¹`, where `G^*_{1ij}(1/2) = 0` and `G^*_{2ij}(1/2) = A(σ_{ii}) A(σ_{jj})`. -/
theorem transformedCovPair_cauchy_quadratic_approx {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι)
    (hii : 0 < S i i) (hjj : 0 < S j j)
    {a : ℝ} (ha_ge : |S i j| / (Real.sqrt (S i i) * Real.sqrt (S j j)) ≤ a) (ha_lt : a < 1) :
    |transformedCovPair S i j (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) -
        (1 / 2) * (cauchyFStarCoeff (S i i) * cauchyFStarCoeff (S j j)) * S i j ^ 2| ≤
      (2 * Real.pi ^ 2 / (Real.pi ^ 2 * Real.sqrt (S i i) * Real.sqrt (S j j) * (1 - a))) *
        (|S i j| / (Real.sqrt (S i i) * Real.sqrt (S j j))) ^ 3 := by
  let g : ℝ → ℂ := fun y : ℝ ↦ ((Real.pi * Real.exp (-|y|) : ℝ) : ℂ)
  have hg_int : Integrable g volume := by
    have h := integrable_exp_neg_abs.const_mul Real.pi
    exact Complex.ofRealCLM.integrable_comp h
  have hg_bd : ∀ y : ℝ, ‖g y‖ ≤ Real.pi := fun y ↦ by
    dsimp only [g]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right Real.pi_pos.le
      (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg y]))
  obtain ⟨hf_l2, hg_l2, hfg_l2⟩ :=
    angularFourierL2_of_integrable_of_norm_le hg_int Real.pi_pos.le hg_bd cauchy_pdf_fourier_pair
  have hG1 : fourierGStar 1 g g (S i i) (S j j) (1 / 2) = 0 := by
    rw [fourierGStar_def]
    have hF1 : ∀ v : ℝ, fourierFStar 1 g v = 0 := fun v ↦ by
      rw [fourierFStar_def]
      have hodd : ∀ y : ℝ, g (-y) * ((-y : ℝ) : ℂ) ^ 1 *
          Complex.exp (-(((-y : ℝ) : ℂ) ^ 2 * (v : ℂ))) =
          -(g y * (y : ℂ) ^ 1 * Complex.exp (-((y : ℂ) ^ 2 * (v : ℂ)))) := fun y ↦ by
        dsimp only [g]
        rw [abs_neg]
        push_cast
        rw [neg_sq]
        ring
      have hint0 : (∫ y : ℝ, g y * (y : ℂ) ^ 1 * Complex.exp (-((y : ℂ) ^ 2 * (v : ℂ)))) = 0 := by
        have hcomp := Measure.measurePreserving_neg (volume : Measure ℝ)
        have heq := hcomp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
          (fun y : ℝ ↦ g y * (y : ℂ) ^ 1 * Complex.exp (-((y : ℂ) ^ 2 * (v : ℂ))))
        simp only [hodd, integral_neg] at heq
        exact CharZero.eq_neg_self_iff.mp heq.symm
      rw [hint0, mul_zero]
    rw [hF1, zero_mul]
  have hG2 : fourierGStar 2 g g (S i i) (S j j) (1 / 2) =
      ((cauchyFStarCoeff (S i i) * cauchyFStarCoeff (S j j) : ℝ) : ℂ) := by
    rw [fourierGStar_def]
    have hsi : S i i * (1 / 2) = S i i / 2 := by ring
    have hsj : S j j * (1 / 2) = S j j / 2 := by ring
    rw [hsi, hsj, fourierFStar_cauchy_two hii, fourierFStar_cauchy_two hjj]
    dsimp only [cauchyFStarCoeff]
    push_cast
    ring
  have hbd := transformedCovPair_fourier_remainder_bound hS i j hii hjj
    hf_l2 hg_l2 hfg_l2 Real.pi_pos.le hg_bd ha_ge ha_lt
  rw [hG1, hG2] at hbd
  have hre : ((0 : ℂ) * (S i j : ℂ) +
      (1 / 2 : ℂ) * ((cauchyFStarCoeff (S i i) * cauchyFStarCoeff (S j j) : ℝ) : ℂ) *
        (S i j : ℂ) ^ 2).re =
      (1 / 2) * (cauchyFStarCoeff (S i i) * cauchyFStarCoeff (S j j)) * S i j ^ 2 := by
    have hinner : (0 : ℂ) * (S i j : ℂ) +
        (1 / 2 : ℂ) * ((cauchyFStarCoeff (S i i) * cauchyFStarCoeff (S j j) : ℝ) : ℂ) *
          (S i j : ℂ) ^ 2 =
        (((1 / 2) * (cauchyFStarCoeff (S i i) * cauchyFStarCoeff (S j j)) *
          S i j ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hinner, Complex.ofReal_re]
  rwa [hre] at hbd

/-- **Erratum E5 counterexample (`paper.tex`, lines 780–782)**: at `z = σ_{ii} = σ_{jj} = 1`, both
`F^*_2(1/2)` and `G^*_{2ij}(1/2)` for `g(y) = π exp(-|y|)` strictly disagree with the printed
formula `A_printed(z) = z⁻¹ (1 - π (1 + z) / √(2z) · e^{1/2} (1 - erf(1 / √(2z))))`. -/
theorem fourierGStar_cauchy_two_ne_printed :
    let g : ℝ → ℂ := fun y ↦ ((Real.pi * Real.exp (-|y|) : ℝ) : ℂ)
    let A_printed : ℝ → ℝ := fun z ↦
      1 / z * (1 - Real.pi * (1 + z) / Real.sqrt (2 * z) * Real.exp (1 / 2) *
        (1 - TauCeti.Real.erf (1 / Real.sqrt (2 * z))))
    fourierFStar 2 g (1 / 2) ≠ ((A_printed 1 : ℝ) : ℂ) ∧
      fourierGStar 2 g g 1 1 (1 / 2) ≠ ((A_printed 1 * A_printed 1 : ℝ) : ℂ) := by
  dsimp only
  let g : ℝ → ℂ := fun y ↦ ((Real.pi * Real.exp (-|y|) : ℝ) : ℂ)
  let erfc_val : ℝ := 1 - TauCeti.Real.erf (1 / Real.sqrt (2 * 1))
  have herfc_pos : 0 < erfc_val := by
    have hpos := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-1)
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      TauCeti.Probability.cdf_gaussianReal_zero_one] at hpos
    dsimp only [erfc_val]
    rw [mul_one]
    linarith
  have hF2 := fourierFStar_cauchy_two (z := 1) zero_lt_one
  rw [show (1 : ℝ) / 2 = 1 / 2 from rfl] at hF2
  let A_true : ℝ := 1 / (1 : ℝ) ^ 2 * (1 - (1 + 1) * Real.sqrt (Real.pi / (2 * 1)) *
    Real.exp (1 / (2 * 1)) * erfc_val)
  let A_prt : ℝ := 1 / (1 : ℝ) * (1 - Real.pi * (1 + 1) / Real.sqrt (2 * 1) *
    Real.exp (1 / 2) * erfc_val)
  change fourierFStar 2 g (1 / 2) = ((A_true : ℝ) : ℂ) at hF2
  have hA_true_neg : A_true < 0 := by
    have hdef : (fourierFStar 2 g (1 / 2)).re = A_true := by
      rw [hF2, Complex.ofReal_re]
    rw [← hdef, fourierFStar_def]
    have hpt : (fun y : ℝ ↦ g y * (y : ℂ) ^ 2 *
          Complex.exp (-((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ)))) =
        fun y : ℝ ↦ ((Real.pi * (y ^ 2 * Real.exp (-|y| - 1 / 2 * y ^ 2)) : ℝ) : ℂ) := by
      ext y
      dsimp only [g]
      push_cast
      calc (Real.pi : ℂ) * Complex.exp (-((|y| : ℝ) : ℂ)) * (y : ℂ) ^ 2 *
              Complex.exp (-((y : ℂ) ^ 2 * (1 / 2)))
          = (Real.pi : ℂ) * ((y : ℂ) ^ 2 *
              (Complex.exp (-((|y| : ℝ) : ℂ)) *
                Complex.exp (-((y : ℂ) ^ 2 * (1 / 2))))) := by ring
        _ = (Real.pi : ℂ) * ((y : ℂ) ^ 2 *
              Complex.exp (-((|y| : ℝ) : ℂ) - 1 / 2 * (y : ℂ) ^ 2)) := by
            rw [← Complex.exp_add]; congr 3; ring
    rw [hpt, ← RCLike.ofReal_eq_complex_ofReal]
    change ((2 * (Real.pi : ℂ))⁻¹ * (-Complex.I) ^ 2 *
      ∫ y : ℝ, RCLike.ofReal (Real.pi * (y ^ 2 * Real.exp (-|y| - 1 / 2 * y ^ 2)))).re < 0
    rw [integral_ofReal, RCLike.ofReal_eq_complex_ofReal, integral_const_mul]
    have hsimpl : ((2 * (Real.pi : ℂ))⁻¹ * (-Complex.I) ^ 2 *
          ((Real.pi * ∫ y : ℝ, y ^ 2 * Real.exp (-|y| - 1 / 2 * y ^ 2) : ℝ) : ℂ)).re =
        -(1 / 2) * ∫ y : ℝ, y ^ 2 * Real.exp (-|y| - 1 / 2 * y ^ 2) := by
      have hi2 : (-Complex.I) ^ 2 = -1 := by
        calc (-Complex.I) ^ 2 = Complex.I ^ 2 := by ring
          _ = -1 := Complex.I_sq
      rw [hi2, Complex.ofReal_mul]
      set J : ℝ := ∫ y : ℝ, y ^ 2 * Real.exp (-|y| - 1 / 2 * y ^ 2)
      have hc : (2 * (Real.pi : ℂ))⁻¹ * (-1 : ℂ) * ((Real.pi : ℂ) * (J : ℂ)) =
          ((-(1 / 2) * J : ℝ) : ℂ) := by
        push_cast; field_simp [Real.pi_ne_zero]
      rw [hc, Complex.ofReal_re]
    rw [hsimpl]
    have hall : Integrable (fun y : ℝ ↦ y ^ 2 * Real.exp (-|y| - 1 / 2 * y ^ 2)) volume := by
      have hdom : Integrable (fun y : ℝ ↦ |y| ^ (2 : ℕ) * Real.exp (-(1 / 2 * y ^ 2))) volume := by
        simpa [Real.rpow_natCast] using
          (_root_.integrable_rpow_mul_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / 2)
            (show (-1 : ℝ) < (2 : ℝ) by norm_num))
      refine hdom.mono' (by fun_prop) (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      gcongr
      linarith [abs_nonneg y]
    have hsub_pos : 0 < ∫ y in Set.Icc (1 : ℝ) 2, Real.exp (-4) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]
      positivity
    have hle1 : (∫ y in Set.Icc (1 : ℝ) 2, Real.exp (-4)) ≤
        ∫ y in Set.Icc (1 : ℝ) 2, y ^ 2 * Real.exp (-|y| - 1 / 2 * y ^ 2) := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hall.integrableOn measurableSet_Icc fun y hy ↦ ?_
      rcases hy with ⟨hy1, hy2⟩
      have hexp : Real.exp (-4) ≤ Real.exp (-|y| - 1 / 2 * y ^ 2) := by
        rw [abs_of_pos (by linarith), Real.exp_le_exp]
        nlinarith
      calc Real.exp (-4) = 1 * Real.exp (-4) := (one_mul _).symm
        _ ≤ y ^ 2 * Real.exp (-|y| - 1 / 2 * y ^ 2) :=
            mul_le_mul (by nlinarith) hexp (Real.exp_pos _).le (sq_nonneg y)
    have hle2 : (∫ y in Set.Icc (1 : ℝ) 2, y ^ 2 * Real.exp (-|y| - 1 / 2 * y ^ 2)) ≤
        ∫ y : ℝ, y ^ 2 * Real.exp (-|y| - 1 / 2 * y ^ 2) :=
      setIntegral_le_integral hall (.of_forall fun y ↦ mul_nonneg (sq_nonneg y) (Real.exp_pos _).le)
    linarith
  have hprt_lt_true : A_prt < A_true := by
    dsimp only [A_prt, A_true]
    have hpi_gt_one : 1 < Real.pi := by linarith [Real.two_le_pi]
    have hsqrt_lt_pi : Real.sqrt Real.pi < Real.pi := by
      have h1 : 1 < Real.sqrt Real.pi := by
        rwa [← Real.sqrt_one, Real.sqrt_lt_sqrt_iff zero_le_one]
      have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
        Real.mul_self_sqrt Real.pi_pos.le
      nlinarith [Real.sqrt_pos.mpr Real.pi_pos]
    have hrad1 : (1 + (1 : ℝ)) * Real.sqrt (Real.pi / (2 * 1)) =
        Real.sqrt Real.pi * Real.sqrt 2 := by
      rw [Real.sqrt_div Real.pi_pos.le, mul_one]
      have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp [hs2_ne]
      rw [Real.sq_sqrt two_pos.le]
      ring
    have hrad2 : Real.pi * (1 + (1 : ℝ)) / Real.sqrt (2 * 1) =
        Real.pi * Real.sqrt 2 := by
      rw [mul_one]
      have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp [hs2_ne]
      rw [Real.sq_sqrt two_pos.le]
      ring
    have hexp_eq : Real.exp (1 / (2 * (1 : ℝ))) = Real.exp (1 / 2) := by norm_num
    rw [one_pow, div_one, hrad1, hrad2, hexp_eq]
    have hpos_fac : 0 < Real.sqrt 2 * Real.exp (1 / 2) * erfc_val := by positivity
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [hF2]
    intro heq
    have h_eq : A_true = A_prt := Complex.ofReal_inj.mp heq
    linarith
  · rw [fourierGStar_def, one_mul, hF2, ← Complex.ofReal_mul]
    intro heq
    have hsq_eq : A_true * A_true = A_prt * A_prt := Complex.ofReal_inj.mp heq
    nlinarith

end Papers.arxiv_2407_00240

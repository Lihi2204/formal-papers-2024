module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Ray, "Component Spectrum of Large
   Sparse Uniformly Random Magical Squares", arXiv:2410.10334, https://arxiv.org/abs/2410.10334v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2410_10334.MagicSquarePoissonized

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Derivative
import Papers.arxiv_2410_10334.PermutationTauberian
import TauCeti.MeasureTheory.Measure.FiniteMeasure.UniformIntegrable
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Moments.Determinacy

/-!
# Central Limit Theorem for Total Component Count of Random `r = 2` Magical Squares

Formalizes the Central Limit Theorem for the total number of irreducible components
$C_n = C(\mathcal{A}_n) = \sum_{i=1}^n \chi_i(\mathcal{A}_n)$ of
$\mathcal{A}_n \sim \mathrm{Uniform}(\mathcal{M}(n, 2))$ from Section 2 (`main.tex` L331–379) of
Souvik Ray, *Component Spectrum of Large Sparse Uniformly Random Magical Squares*
(`arXiv:2410.10334v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Moment generating formula (`main.tex` L337–340)**: specializing the formal cycle index series
   `magicSquareCycleIndexSeries_two_eq` to $t_k \equiv t$ expresses
   $\mathbb{E}_n[t^{C(\mathcal{A}_n)}]$ for $t > 0$ as
   $\sum_{k=0}^n \mathrm{cltSummand}(t, n, k)$.
2. **Gamma–factorial ratio bounds and dominated convergence (`main.tex` L341–369)**: for any
   sequence $t_n \to 1$, Bohr–Mollerup log-convexity of $\Gamma$ and the Tauberian asymptotic
   $\sqrt{n}\, \beta_n \to \sqrt{e / \pi}$ yield a uniform summable majorant and termwise limits
   giving $n^{(1 - t_n)/2} \mathbb{E}_n[t_n^{C(\mathcal{A}_n)}] \to 1$.
3. **MGF convergence and Gaussian CLT (`main.tex` L331–334, L369–378)**: for
   `centeredScaledTotalComponents n A := (C(A) - (1/2) log n) / √((1/2) log n)`, the MGF at any
   `s : ℝ` converges to `exp (s ^ 2 / 2)`. Tightness, subsequential uniform integrability, and MGF
   determinacy yield `TendstoInDistribution` to `gaussianReal 0 1`.

## Main declarations

* `Papers.arxiv_2410_10334.MagicSquare.cltSummand`, `cltSummand_def`, `cltSummand_of_gt`,
  `cltSummand_of_le`: summand $u_{n,k}(t)$ of the generating-function expansion.
* `Papers.arxiv_2410_10334.MagicSquare.integral_pow_totalComponents_two_eq_sum`,
  `integral_pow_totalComponents_two`:
  exact finite-`n` formula for $\mathbb{E}_n[t^{C(\mathcal{A}_n)}]$.
* `Papers.arxiv_2410_10334.MagicSquare.tendsto_rpow_mul_integral_pow_totalComponents_two`:
  $n^{(1 - t_n)/2} \mathbb{E}_n[t_n^{C(\mathcal{A}_n)}] \to 1$ whenever $t_n \to 1$.
* `Papers.arxiv_2410_10334.MagicSquare.centeredScaledTotalComponents`,
  `centeredScaledTotalComponents_def`,
  `tendsto_integral_exp_centeredScaledTotalComponents`,
  `tendstoInDistribution_centeredScaledTotalComponents`: MGF convergence and Gaussian CLT.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.10334v1`, Section 2):

* Exact expectation formula (`main.tex` L338–340): `integral_pow_totalComponents_two_eq_sum`,
  `integral_pow_totalComponents_two`.
* Asymptotic moment convergence (`main.tex` L341–369):
  `tendsto_rpow_mul_integral_pow_totalComponents_two`.
* MGF convergence & Section 2 CLT (`main.tex` L331–334, L369–378):
  `centeredScaledTotalComponents`, `tendsto_integral_exp_centeredScaledTotalComponents`,
  `tendstoInDistribution_centeredScaledTotalComponents`.

## Formalization Notes

* **`main.tex` L332 (Theorem statement, `arXiv:2410.10334v1`)**: The theorem statement prints
  $\mathcal{A}_n \sim \mathrm{Uniform}(\mathcal{M}(n, r))$ with a free parameter $r$, whereas the
  preceding paragraph (L326–330) and the entire proof (L337–378) specialize to $r = 2$ (for
  $r = 1$, $C_n = n$, while for $r \ge 3$, $C_n \to 1$ in probability by `\label{rgeq3}`).
  Formalized for `r = 2` (`uniformMagicSquare n 2`).
* **`main.tex` L369–376 (Proof normalization typo, `arXiv:2410.10334v1`)**: In L369 the proof
  sets $\sigma_n^2 = \log n$ and computes limiting cumulant $s^2 / 4$ (corresponding to
  $\mathrm{N}(0, 1/2)$), whereas the theorem statement (L333) normalizes by
  $\sqrt{\frac{1}{2} \log n}$ and asserts convergence to $\mathrm{N}(0, 1)$ (cumulant $s^2 / 2$).
  Using $\sigma_n = \sqrt{\frac{1}{2} \log n}$ gives limiting MGF $\exp(s^2 / 2)$ matching
  `gaussianReal 0 1`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Nat PowerSeries Topology

namespace Papers.arxiv_2410_10334.MagicSquare

/-! ### 1. Exact Generating-Function Formula for $\mathbb{E}_n[t^{C(\mathcal{A}_n)}]$ -/

section GeneratingFormula

/-- Summand $u_{n, k}(t)$ from `main.tex` L342–344 for the generating-function expansion of
$\mathbb{E}_n[t^{C(\mathcal{A}_n)}]$. -/
noncomputable def cltSummand (t : ℝ) (n k : ℕ) : ℝ :=
  if k ≤ n then
    ((n ! : ℝ) ^ 2 / ((magicSquareCount n 2 : ℝ) * Real.Gamma (t / 2))) *
      (t ^ k * Real.Gamma (t / 2 + ((n - k : ℕ) : ℝ)) /
        ((2 : ℝ) ^ k * ((n - k)! : ℝ) * (k ! : ℝ)))
  else 0

/-- Definitional unfolding of `cltSummand`. -/
theorem cltSummand_def (t : ℝ) (n k : ℕ) :
    cltSummand t n k =
      if k ≤ n then
        ((n ! : ℝ) ^ 2 / ((magicSquareCount n 2 : ℝ) * Real.Gamma (t / 2))) *
          (t ^ k * Real.Gamma (t / 2 + ((n - k : ℕ) : ℝ)) /
            ((2 : ℝ) ^ k * ((n - k)! : ℝ) * (k ! : ℝ)))
      else 0 := by rfl

/-- Beyond `k = n`, `cltSummand t n k = 0`. -/
@[simp]
theorem cltSummand_of_gt {t : ℝ} {n k : ℕ} (hk : n < k) : cltSummand t n k = 0 := by
  rw [cltSummand_def, ite_eq_right (Nat.not_le_of_lt hk)]

/-- For `k ≤ n`, explicit formula for `cltSummand t n k`. -/
theorem cltSummand_of_le {t : ℝ} {n k : ℕ} (hk : k ≤ n) :
    cltSummand t n k =
      ((n ! : ℝ) ^ 2 / ((magicSquareCount n 2 : ℝ) * Real.Gamma (t / 2))) *
        (t ^ k * Real.Gamma (t / 2 + ((n - k : ℕ) : ℝ)) /
          ((2 : ℝ) ^ k * ((n - k)! : ℝ) * (k ! : ℝ))) := by
  rw [cltSummand_def, ite_eq_left hk]

private lemma binomialSeries_eq_exp_log (a : ℝ) :
    PowerSeries.rescale (-1 : ℝ) (PowerSeries.binomialSeries ℝ a) =
      (PowerSeries.exp ℝ).subst
        (PowerSeries.mk fun n ↦ if 1 ≤ n then (-a) * (1 / (n : ℝ)) else 0) := by
  let B : PowerSeries ℝ := PowerSeries.rescale (-1 : ℝ) (PowerSeries.binomialSeries ℝ a)
  let g : PowerSeries ℝ := PowerSeries.mk fun n ↦ if 1 ≤ n then (-a) * (1 / (n : ℝ)) else 0
  have hB0 : PowerSeries.constantCoeff B = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      PowerSeries.binomialSeries_coeff]
    simp
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp
  have h1X_dB : (1 - PowerSeries.X) * d⁄dX B = PowerSeries.C (-a) * B := by
    have hdb := PowerSeries.derivative_binomialSeries (R := ℝ) a
    have hres := congrArg (PowerSeries.rescale (-1 : ℝ)) hdb
    have hderiv_res : d⁄dX B = -(PowerSeries.rescale (-1 : ℝ)
        (d⁄dX (PowerSeries.binomialSeries ℝ a))) := by
      ext n; rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, map_neg,
        PowerSeries.coeff_rescale, PowerSeries.coeff_derivative, pow_succ]
      ring
    have h1X : PowerSeries.rescale (-1 : ℝ) (1 + PowerSeries.X) = 1 - PowerSeries.X := by
      ext n; rw [PowerSeries.coeff_rescale, map_sub, map_add, PowerSeries.coeff_one,
        PowerSeries.coeff_X]
      cases n with
      | zero => simp
      | succ m => cases m <;> simp
    have hresC : PowerSeries.rescale (-1 : ℝ) (PowerSeries.C a) = PowerSeries.C a := by
      ext n; rw [PowerSeries.coeff_rescale]; cases n <;> simp
    rw [map_mul, map_mul, h1X, hresC] at hres
    rw [hderiv_res, mul_neg, hres, ← neg_mul, ← map_neg]
  have hdg : (1 - PowerSeries.X) * d⁄dX g = PowerSeries.C (-a) := by
    ext n; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, sub_zero, PowerSeries.coeff_C, ite_eq_left rfl]; simp
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mk,
        PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero m)]
      have h1 : 1 ≤ m + 1 + 1 := by omega
      have h2 : 1 ≤ m + 1 := by omega
      rw [ite_eq_left h1, ite_eq_left h2]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hm1, hm2]; ring
  have h1X_unit : (1 - PowerSeries.X : PowerSeries ℝ) * PowerSeries.mk (fun _ ↦ (1 : ℝ)) = 1 := by
    ext n; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk]
    cases n with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ m => simp [PowerSeries.coeff_succ_X_mul]
  have hdB_eq : d⁄dX B = B * d⁄dX g := by
    have h1 : (1 - PowerSeries.X) * (d⁄dX B) = (1 - PowerSeries.X) * (B * d⁄dX g) := by
      rw [h1X_dB, mul_left_comm, hdg, mul_comm]
    calc d⁄dX B = (PowerSeries.mk (fun _ ↦ (1 : ℝ)) * (1 - PowerSeries.X)) * d⁄dX B := by
          rw [mul_comm (PowerSeries.mk _), h1X_unit, one_mul]
      _ = PowerSeries.mk (fun _ ↦ (1 : ℝ)) * ((1 - PowerSeries.X) * d⁄dX B) := by ring
      _ = PowerSeries.mk (fun _ ↦ (1 : ℝ)) * ((1 - PowerSeries.X) * (B * d⁄dX g)) := by rw [h1]
      _ = (PowerSeries.mk (fun _ ↦ (1 : ℝ)) * (1 - PowerSeries.X)) * (B * d⁄dX g) := by ring
      _ = B * d⁄dX g := by rw [mul_comm (PowerSeries.mk _), h1X_unit, one_mul]
  have hg_neg : PowerSeries.constantCoeff (-g) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_neg,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0, neg_zero]
  have hsng := PowerSeries.HasSubst.of_constantCoeff_zero' hg_neg
  have hc0 : PowerSeries.constantCoeff ((PowerSeries.exp ℝ).subst (-g)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_subst' hsng]
    have ht (d : ℕ) : PowerSeries.coeff d (PowerSeries.exp ℝ) • PowerSeries.coeff 0 ((-g) ^ d) =
        if d = 0 then 1 else 0 := by
      cases d with
      | zero => simp
      | succ m =>
        rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
        simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hg_neg]
    rw [finsum_congr ht, finsum_eq_single _ 0 (fun d hd ↦ ite_eq_right hd), ite_eq_left rfl]
  have hprod : B * (PowerSeries.exp ℝ).subst (-g) = 1 := by
    refine PowerSeries.derivative.ext ?_ (by rw [map_mul, hB0, hc0, mul_one, map_one])
    rw [Derivation.leibniz, PowerSeries.derivative_subst hsng, PowerSeries.derivative_exp,
      hdB_eq, Derivation.map_neg, Derivation.map_one_eq_zero]
    simp only [smul_eq_mul]; ring
  have hinv : (PowerSeries.exp ℝ).subst (-g) * (PowerSeries.exp ℝ).subst g = 1 := by
    rw [← exp_subst_add_zero hg_neg hg0, neg_add_cancel,
      PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp, map_one]
    simp
  calc B = B * ((PowerSeries.exp ℝ).subst (-g) * (PowerSeries.exp ℝ).subst g) := by
        rw [hinv, mul_one]
    _ = (B * (PowerSeries.exp ℝ).subst (-g)) * (PowerSeries.exp ℝ).subst g := by ring
    _ = (PowerSeries.exp ℝ).subst g := by rw [hprod, one_mul]

private lemma neg_one_pow_mul_choose_eq_gamma {t : ℝ} (ht : 0 < t) (m : ℕ) :
    (-1 : ℝ) ^ m * Ring.choose (-t / 2) m =
      Real.Gamma (t / 2 + (m : ℝ)) / (Real.Gamma (t / 2) * (m ! : ℝ)) := by
  have hΓ0 : Real.Gamma (t / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  induction m with
  | zero => simp [hΓ0]
  | succ k ih =>
    have hrec : ((k + 1 : ℕ) : ℝ) * Ring.choose (-t / 2) (k + 1) =
        (-t / 2 - (k : ℝ)) * Ring.choose (-t / 2) k := by
      have h1 := Ring.descPochhammer_eq_factorial_smul_choose (-t / 2) (k + 1)
      have h2 := Ring.descPochhammer_eq_factorial_smul_choose (-t / 2) k
      have h3 : (descPochhammer ℤ (k + 1)).smeval (-t / 2) =
          (descPochhammer ℤ k).smeval (-t / 2) * (-t / 2 - (k : ℝ)) := by
        rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
          Polynomial.smeval_X, Polynomial.smeval_natCast]; simp
      rw [h1, h2, Nat.factorial_succ, nsmul_eq_mul, nsmul_eq_mul] at h3
      push_cast at h3 ⊢
      have hk0 : (k ! : ℝ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hk0; linarith
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hstep : (-1 : ℝ) ^ (k + 1) * Ring.choose (-t / 2) (k + 1) =
        ((t / 2 + (k : ℝ)) / ((k + 1 : ℕ) : ℝ)) * ((-1 : ℝ) ^ k * Ring.choose (-t / 2) k) := by
      rw [pow_succ, div_mul_eq_mul_div, eq_div_iff hk1]
      linear_combination -(-1 : ℝ) ^ k * hrec
    have hΓstep : Real.Gamma (t / 2 + ((k + 1 : ℕ) : ℝ)) =
        (t / 2 + (k : ℝ)) * Real.Gamma (t / 2 + (k : ℝ)) := by
      have hne : t / 2 + (k : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hne]
    rw [hstep, ih, hΓstep, Nat.factorial_succ]
    push_cast
    field_simp [hΓ0]

/-- Exact finite-`n` formula (`main.tex` L340) as a finite sum over `Finset.range (n + 1)`. -/
theorem integral_pow_totalComponents_two_eq_sum {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∫ A, t ^ totalComponents A ∂uniformMagicSquare n 2 =
      ∑ k ∈ Finset.range (n + 1), cltSummand t n k := by
  have hseries :
      magicSquareCycleIndexSeries ℝ 2 (fun _ ↦ t) =
        (PowerSeries.exp ℝ).subst (PowerSeries.C (t / 2) * PowerSeries.X) *
          PowerSeries.rescale (-1 : ℝ) (PowerSeries.binomialSeries ℝ (-t / 2)) := by
    rw [magicSquareCycleIndexSeries_two_eq ℝ (fun _ ↦ t), binomialSeries_eq_exp_log (-t / 2),
      ← exp_subst_add_zero]
    · congr 1; ext m
      rw [map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      rcases m with _ | _ | j
      · simp
      · simp; ring
      · rw [ite_eq_right (by omega : j + 2 ≠ 1), ite_eq_left (by omega : 2 ≤ j + 2),
          ite_eq_left (by omega : 1 ≤ j + 2), mul_zero, zero_add]
        simp only [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div,
          Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]
        ring
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X]; simp
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp
  have hcoeff := congrArg (PowerSeries.coeff n) hseries
  rw [coeff_magicSquareCycleIndexSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      PowerSeries.coeff i ((PowerSeries.exp ℝ).subst (PowerSeries.C (t / 2) * PowerSeries.X)) *
      PowerSeries.coeff j
        (PowerSeries.rescale (-1 : ℝ) (PowerSeries.binomialSeries ℝ (-t / 2))))] at hcoeff
  have hexp (k : ℕ) :
      PowerSeries.coeff k ((PowerSeries.exp ℝ).subst (PowerSeries.C (t / 2) * PowerSeries.X)) =
        (t / 2) ^ k / (k ! : ℝ) := by
    have h0 : PowerSeries.constantCoeff (PowerSeries.C (t / 2) * PowerSeries.X) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X]; simp
    rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' h0)]
    have hterm (d : ℕ) : PowerSeries.coeff d (PowerSeries.exp ℝ) •
        PowerSeries.coeff k ((PowerSeries.C (t / 2) * PowerSeries.X) ^ d) =
        if d = k then (t / 2) ^ k / (k ! : ℝ) else 0 := by
      rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_exp,
        smul_eq_mul, map_div₀, map_one, map_natCast]
      by_cases h : d = k
      · subst h; simp; ring
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
    rw [finsum_congr hterm, finsum_eq_single _ k (fun d hd ↦ ite_eq_right hd), ite_eq_left rfl]
  have hsumA : (∑ A : MagicSquare n 2, ∏ i ∈ Finset.Icc 1 n, t ^ componentCount A i) =
      ∑ A : MagicSquare n 2, t ^ totalComponents A :=
    Finset.sum_congr rfl fun A _ ↦ by rw [Finset.prod_pow_eq_pow_sum, ← totalComponents_def]
  rw [hsumA] at hcoeff
  have hint : ∫ A, t ^ totalComponents A ∂uniformMagicSquare n 2 =
      (magicSquareCount n 2 : ℝ)⁻¹ * ∑ A : MagicSquare n 2, t ^ totalComponents A := by
    rw [uniformMagicSquare_def, TauCeti.Probability.integral_uniformOn_univ,
      Fintype.card_eq_nat_card, Nat.card_eq_fintype_card, ← magicSquareCount_def, smul_eq_mul]
  rw [hint]
  have hfac0 : (n ! : ℝ) ≠ 0 := by positivity
  have hcnt0 : (magicSquareCount n 2 : ℝ) ≠ 0 := by
    exact_mod_cast (magicSquareCount_pos n 2).ne'
  have hsum_eq : (∑ A : MagicSquare n 2, t ^ totalComponents A) =
      (n ! : ℝ) ^ 2 * ∑ k ∈ Finset.range (n + 1), ((t / 2) ^ k / (k ! : ℝ)) *
        ((-1 : ℝ) ^ (n - k) * Ring.choose (-t / 2) (n - k)) := by
    have hcoeff' : (1 / ((n ! : ℝ) ^ 2)) * ∑ A : MagicSquare n 2, t ^ totalComponents A =
        ∑ k ∈ Finset.range (n + 1), ((t / 2) ^ k / (k ! : ℝ)) *
          ((-1 : ℝ) ^ (n - k) * Ring.choose (-t / 2) (n - k)) := by
      simpa only [Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div,
        Rat.cast_one, Rat.cast_pow, Rat.cast_natCast, hexp, PowerSeries.coeff_rescale,
        PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one] using hcoeff
    calc ∑ A : MagicSquare n 2, t ^ totalComponents A
      _ = (n ! : ℝ) ^ 2 * ((1 / ((n ! : ℝ) ^ 2)) *
            ∑ A : MagicSquare n 2, t ^ totalComponents A) := by
          field_simp [hfac0]
      _ = _ := by rw [hcoeff']
  rw [hsum_eq, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [cltSummand_of_le hkn, neg_one_pow_mul_choose_eq_gamma ht (n - k)]
  have hΓ0 : Real.Gamma (t / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [div_pow]
  field_simp [hcnt0, hΓ0]

/-- Exact infinite-sum form (`main.tex` L341–346): for every $t > 0$ and $n \in \mathbb{N}$,
$\mathbb{E}_n[t^{C(\mathcal{A}_n)}] = \sum_{k=0}^\infty \mathrm{cltSummand}(t, n, k)$. -/
theorem integral_pow_totalComponents_two {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∫ A, t ^ totalComponents A ∂uniformMagicSquare n 2 = ∑' k : ℕ, cltSummand t n k := by
  rw [integral_pow_totalComponents_two_eq_sum ht n, tsum_eq_sum]
  intro k hk
  rw [cltSummand_of_gt]
  exact Nat.lt_of_not_ge fun hkn ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))

end GeneratingFormula

/-! ### 2. Gamma–Factorial Estimates and Dominated Convergence -/

section GammaDominatedConvergence

private lemma log_gamma_eq (y : ℝ) (hy : 0 < y) :
    (Real.log ∘ Real.Gamma) (y + 1) = (Real.log ∘ Real.Gamma) y + Real.log y := by
  simp only [Function.comp_apply, Real.Gamma_add_one hy.ne',
    Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne', add_comm]

private lemma gamma_add_nat_le_factorial_mul_rpow {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    Real.Gamma (x + (m : ℝ)) ≤ (m ! : ℝ) * (m : ℝ) ^ (x - 1) := by
  have hle := Real.BohrMollerup.f_add_nat_le Real.convexOn_log_Gamma
    (fun {y} hy ↦ log_gamma_eq y hy) (by omega : m ≠ 0) hx0 hx1
  simp only [Function.comp_apply] at hle
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hΓm : Real.Gamma (m : ℝ) = ((m - 1)! : ℝ) := by
    have : (m : ℝ) = (((m - 1 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (Nat.sub_add_cancel hm).symm
    rw [this, Real.Gamma_nat_eq_factorial]
  rw [hΓm, add_comm (m : ℝ) x, ← Real.log_rpow hm_pos,
    ← Real.log_mul (by positivity) (by positivity),
    Real.log_le_log_iff (Real.Gamma_pos_of_pos (by positivity)) (by positivity)] at hle
  have hfac : ((m - 1)! : ℝ) = (m ! : ℝ) / (m : ℝ) := by
    have : m ! = m * (m - 1)! := (Nat.mul_factorial_pred (by omega : m ≠ 0)).symm
    have h := congrArg (Nat.cast : ℕ → ℝ) this
    push_cast at h
    rw [h]; field_simp [hm_pos.ne']
  rw [hfac, div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub_one hm_pos.ne'] at hle
  exact hle

private lemma one_sub_inv_le_gamma_ratio {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    {m : ℕ} (hm : 2 ≤ m) :
    1 - 1 / (m : ℝ) ≤ Real.Gamma (x + (m : ℝ)) / ((m ! : ℝ) * (m : ℝ) ^ (x - 1)) := by
  have hge := Real.BohrMollerup.f_add_nat_ge Real.convexOn_log_Gamma
    (fun {y} hy ↦ log_gamma_eq y hy) hm hx0
  simp only [Function.comp_apply] at hge
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hΓm : Real.Gamma (m : ℝ) = ((m - 1)! : ℝ) := by
    have : (m : ℝ) = (((m - 1 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm
    rw [this, Real.Gamma_nat_eq_factorial]
  rw [hΓm, add_comm (m : ℝ) x, ← Real.log_rpow hm1_pos,
    ← Real.log_mul (by positivity) (by positivity),
    Real.log_le_log_iff (by positivity) (Real.Gamma_pos_of_pos (by positivity))] at hge
  have hfac : ((m - 1)! : ℝ) = (m ! : ℝ) / (m : ℝ) := by
    have : m ! = m * (m - 1)! := (Nat.mul_factorial_pred (by omega : m ≠ 0)).symm
    have h := congrArg (Nat.cast : ℕ → ℝ) this
    push_cast at h
    rw [h]; field_simp [hm_pos.ne']
  have hbase_le : ((m : ℝ) - 1) / (m : ℝ) ≤ 1 := by
    rw [div_le_one hm_pos]; linarith
  have hbase_pos : 0 < ((m : ℝ) - 1) / (m : ℝ) := div_pos hm1_pos hm_pos
  have hrpow_ge : ((m : ℝ) - 1) / (m : ℝ) ≤ (((m : ℝ) - 1) / (m : ℝ)) ^ x := by
    conv_lhs => rw [← Real.rpow_one (((m : ℝ) - 1) / (m : ℝ))]
    exact Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le hx1
  rw [Real.div_rpow hm1_pos.le hm_pos.le] at hrpow_ge
  have hnum_eq : ((m : ℝ) - 1) / (m : ℝ) = 1 - 1 / (m : ℝ) := by
    field_simp [hm_pos.ne']
  rw [← hnum_eq]
  rw [le_div_iff₀ (by positivity)]
  calc (((m : ℝ) - 1) / (m : ℝ)) * ((m ! : ℝ) * (m : ℝ) ^ (x - 1))
    _ ≤ (((m : ℝ) - 1) ^ x / (m : ℝ) ^ x) * ((m ! : ℝ) * (m : ℝ) ^ (x - 1)) := by
        gcongr
    _ = ((m ! : ℝ) / (m : ℝ)) * ((m : ℝ) - 1) ^ x := by
        rw [Real.rpow_sub hm_pos, Real.rpow_one]
        field_simp [hm_pos.ne']
    _ ≤ Real.Gamma (x + (m : ℝ)) := by rwa [hfac] at hge

private lemma one_le_gamma_of_Ioc {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    1 ≤ Real.Gamma x := by
  have h := Real.Gamma_strictAntiOn_Ioc.antitoneOn ⟨hx0, hx1⟩ ⟨zero_lt_one, le_rfl⟩ hx1
  rwa [Real.Gamma_one] at h

private lemma exists_bound_inv_sqrt_mul_magicSquareBeta :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (n ! : ℝ) ^ 2 / ((magicSquareCount n 2 : ℝ) * Real.sqrt n) ≤ C := by
  have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt n * magicSquareBeta n)⁻¹) atTop
      (𝓝 (Real.sqrt (Real.exp 1 / Real.pi))⁻¹) :=
    tendsto_sqrt_mul_magicSquareBeta.inv₀ (by positivity)
  obtain ⟨N, hN⟩ := (hinv.eventually (eventually_le_nhds (lt_add_one _))).exists_forall_of_atTop
  let C : ℝ := (Real.sqrt (Real.exp 1 / Real.pi))⁻¹ + 1 +
    ∑ m ∈ Finset.range N, (Real.sqrt m * magicSquareBeta m)⁻¹
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.range N, (Real.sqrt m * magicSquareBeta m)⁻¹ :=
    Finset.sum_nonneg fun m _ ↦ by
      have hm : 0 ≤ magicSquareBeta m := by rw [magicSquareBeta_def]; positivity
      positivity
  refine ⟨C, by positivity, fun n hn ↦ ?_⟩
  have hbeta : 0 < magicSquareBeta n := by
    rw [magicSquareBeta_def]
    have hcnt : 0 < (magicSquareCount n 2 : ℝ) := by exact_mod_cast magicSquareCount_pos n 2
    positivity
  have heq : (n ! : ℝ) ^ 2 / ((magicSquareCount n 2 : ℝ) * Real.sqrt n) =
      (Real.sqrt n * magicSquareBeta n)⁻¹ := by
    rw [magicSquareBeta_def]
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hcnt : (magicSquareCount n 2 : ℝ) ≠ 0 := by
      exact_mod_cast (magicSquareCount_pos n 2).ne'
    field_simp [hsq.ne', hcnt]
  rw [heq]
  by_cases hnN : N ≤ n
  · exact (hN n hnN).trans (le_add_of_nonneg_right hsum_nn)
  · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge hnN)
    have hle := Finset.single_le_sum (f := fun m : ℕ ↦ (Real.sqrt m * magicSquareBeta m)⁻¹)
      (fun m _ ↦ by
        have hm : 0 ≤ magicSquareBeta m := by rw [magicSquareBeta_def]; positivity
        positivity) hmem
    exact hle.trans (le_add_of_nonneg_left (by positivity))

private lemma cltSummand_majorant_bound {C t : ℝ} {n k : ℕ}
    (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 2) (hn : 1 ≤ n)
    (hC : (n ! : ℝ) ^ 2 / ((magicSquareCount n 2 : ℝ) * Real.sqrt n) ≤ C) :
    ‖(n : ℝ) ^ ((1 - t) / 2) * cltSummand t n k‖ ≤ C * ((k : ℝ) + 1) / (k ! : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hx0 : 0 < t / 2 := by linarith
  have hx1 : t / 2 ≤ 1 := by linarith
  have hΓ_ge : 1 ≤ Real.Gamma (t / 2) := one_le_gamma_of_Ioc hx0 hx1
  by_cases hkn : k ≤ n
  · have hnn : 0 ≤ (n : ℝ) ^ ((1 - t) / 2) * cltSummand t n k := by
      rw [cltSummand_of_le hkn]
      have hΓ1 := Real.Gamma_pos_of_pos hx0
      have hΓ2 := Real.Gamma_pos_of_pos (by positivity : 0 < t / 2 + ((n - k : ℕ) : ℝ))
      positivity
    rw [Real.norm_of_nonneg hnn, cltSummand_of_le hkn]
    have ht2k : (t / 2) ^ k ≤ 1 := pow_le_one₀ hx0.le hx1
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · simp only [Nat.sub_self, Nat.cast_zero, add_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
      have hΓ0 : Real.Gamma (t / 2) ≠ 0 := (Real.Gamma_pos_of_pos hx0).ne'
      have hcnt : (magicSquareCount k 2 : ℝ) ≠ 0 := by
        exact_mod_cast (magicSquareCount_pos k 2).ne'
      have hpow_k : (k : ℝ) ^ (1 - t / 2) =
          (k : ℝ) ^ ((1 - t) / 2) * (k : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hn_pos]
        congr 1; ring
      have heq : (k : ℝ) ^ ((1 - t) / 2) *
            (((k ! : ℝ) ^ 2 / ((magicSquareCount k 2 : ℝ) * Real.Gamma (t / 2))) *
              (t ^ k * Real.Gamma (t / 2) / ((2 : ℝ) ^ k * (k ! : ℝ)))) =
          ((k ! : ℝ) ^ 2 / ((magicSquareCount k 2 : ℝ) * Real.sqrt k)) *
            ((t / 2) ^ k / (k ! : ℝ)) * (k : ℝ) ^ (1 - t / 2) := by
        rw [div_pow, Real.sqrt_eq_rpow, hpow_k]
        have hk_rpow : (k : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
        field_simp [hΓ0, hcnt, hk_rpow]
      rw [heq]
      have hpow_le : (k : ℝ) ^ (1 - t / 2) ≤ (k : ℝ) + 1 := by
        have h1 : (k : ℝ) ^ (1 - t / 2) ≤ (k : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
        rw [Real.rpow_one] at h1
        linarith
      have hC0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ _).trans hC
      calc ((k ! : ℝ) ^ 2 / ((magicSquareCount k 2 : ℝ) * Real.sqrt k)) *
            ((t / 2) ^ k / (k ! : ℝ)) * (k : ℝ) ^ (1 - t / 2)
        _ ≤ C * (1 / (k ! : ℝ)) * ((k : ℝ) + 1) := by gcongr
        _ = C * ((k : ℝ) + 1) / (k ! : ℝ) := by ring
    · have hm : 1 ≤ n - k := Nat.sub_pos_of_lt hlt
      have hm_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr hm
      have hΓ_up := gamma_add_nat_le_factorial_mul_rpow hx0 hx1 hm
      have hΓinv : (Real.Gamma (t / 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΓ_ge
      have hstep1 : (n : ℝ) ^ ((1 - t) / 2) *
            (((n ! : ℝ) ^ 2 / ((magicSquareCount n 2 : ℝ) * Real.Gamma (t / 2))) *
              (t ^ k * Real.Gamma (t / 2 + ((n - k : ℕ) : ℝ)) /
                ((2 : ℝ) ^ k * ((n - k)! : ℝ) * (k ! : ℝ)))) ≤
          ((n ! : ℝ) ^ 2 / ((magicSquareCount n 2 : ℝ) * Real.sqrt n)) *
            (Real.Gamma (t / 2))⁻¹ * ((t / 2) ^ k / (k ! : ℝ)) *
            ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (1 - t / 2) := by
        have hid : (n : ℝ) ^ ((1 - t) / 2) *
              (((n ! : ℝ) ^ 2 / ((magicSquareCount n 2 : ℝ) * Real.Gamma (t / 2))) *
                (t ^ k * Real.Gamma (t / 2 + ((n - k : ℕ) : ℝ)) /
                  ((2 : ℝ) ^ k * ((n - k)! : ℝ) * (k ! : ℝ)))) =
            ((n ! : ℝ) ^ 2 / ((magicSquareCount n 2 : ℝ) * Real.sqrt n)) *
              (Real.Gamma (t / 2))⁻¹ * ((t / 2) ^ k / (k ! : ℝ)) *
              ((n : ℝ) ^ (1 - t / 2) *
                (Real.Gamma (t / 2 + ((n - k : ℕ) : ℝ)) / ((n - k)! : ℝ))) := by
          rw [div_pow, Real.sqrt_eq_rpow]
          have hpow : (1 - t / 2 : ℝ) = 1 / 2 + (1 - t) / 2 := by ring
          rw [hpow, Real.rpow_add hn_pos]
          field_simp
        rw [hid]
        have hΓ_div : Real.Gamma (t / 2 + ((n - k : ℕ) : ℝ)) / ((n - k)! : ℝ) ≤
            ((n - k : ℕ) : ℝ) ^ (t / 2 - 1) := by
          rw [div_le_iff₀ (by positivity), mul_comm]; exact hΓ_up
        have hpow_div : (n : ℝ) ^ (1 - t / 2) * ((n - k : ℕ) : ℝ) ^ (t / 2 - 1) =
            ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (1 - t / 2) := by
          rw [Real.div_rpow hn_pos.le hm_pos.le,
            show t / 2 - 1 = -(1 - t / 2) by ring,
            Real.rpow_neg hm_pos.le, ← div_eq_mul_inv]
        rw [← hpow_div]
        have h1nn :
            0 ≤ (n ! : ℝ) ^ 2 / ((magicSquareCount n 2 : ℝ) * Real.sqrt n) := by positivity
        have h2nn : 0 ≤ (Real.Gamma (t / 2))⁻¹ := by positivity
        have h3nn : 0 ≤ (t / 2) ^ k / (k ! : ℝ) := by positivity
        have h4nn : 0 ≤ (n : ℝ) ^ (1 - t / 2) := by positivity
        gcongr
      have hdiv_ge : 1 ≤ (n : ℝ) / ((n - k : ℕ) : ℝ) := by
        rw [one_le_div hm_pos]
        exact_mod_cast Nat.sub_le n k
      have hpow_le : ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (1 - t / 2) ≤
          (n : ℝ) / ((n - k : ℕ) : ℝ) := by
        have h := Real.rpow_le_rpow_of_exponent_le hdiv_ge (by linarith : 1 - t / 2 ≤ 1)
        rwa [Real.rpow_one] at h
      have hdiv_le_nat : n ≤ (k + 1) * (n - k) := by
        zify [hkn]; nlinarith
      have hdiv_le : (n : ℝ) / ((n - k : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
        rw [div_le_iff₀ hm_pos]
        exact_mod_cast hdiv_le_nat
      calc (n : ℝ) ^ ((1 - t) / 2) *
            (((n ! : ℝ) ^ 2 / ((magicSquareCount n 2 : ℝ) * Real.Gamma (t / 2))) *
              (t ^ k * Real.Gamma (t / 2 + ((n - k : ℕ) : ℝ)) /
                ((2 : ℝ) ^ k * ((n - k)! : ℝ) * (k ! : ℝ))))
        _ ≤ ((n ! : ℝ) ^ 2 / ((magicSquareCount n 2 : ℝ) * Real.sqrt n)) *
              (Real.Gamma (t / 2))⁻¹ * ((t / 2) ^ k / (k ! : ℝ)) *
              ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (1 - t / 2) := hstep1
        _ ≤ C * 1 * (1 / (k ! : ℝ)) * ((k : ℝ) + 1) := by
            have hpow_k : ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (1 - t / 2) ≤ (k : ℝ) + 1 :=
              hpow_le.trans hdiv_le
            have hC0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ _).trans hC
            have hleft : ((n ! : ℝ) ^ 2 / ((magicSquareCount n 2 : ℝ) * Real.sqrt n)) *
                (Real.Gamma (t / 2))⁻¹ * ((t / 2) ^ k / (k ! : ℝ)) ≤
                C * 1 * (1 / (k ! : ℝ)) := by
              gcongr
            exact mul_le_mul hleft hpow_k (by positivity) (by positivity)
        _ = C * ((k : ℝ) + 1) / (k ! : ℝ) := by ring
  · rw [cltSummand_of_gt (Nat.lt_of_not_ge hkn), mul_zero, norm_zero]
    have hC0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ _).trans hC
    positivity

private lemma summable_add_one_div_factorial :
    Summable fun k : ℕ ↦ ((k : ℝ) + 1) / (k ! : ℝ) := by
  have h1 : Summable fun k : ℕ ↦ (1 : ℝ) / (k ! : ℝ) := by
    simpa only [one_pow] using Real.summable_pow_div_factorial 1
  have h2 : Summable fun k : ℕ ↦ (k : ℝ) / (k ! : ℝ) := by
    rw [← summable_nat_add_iff 1]
    refine h1.congr fun k ↦ ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1]
  simpa only [add_div] using h2.add h1

private lemma tendsto_gamma_ratio_shifted {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 1)) (k : ℕ) :
    Tendsto (fun n : ℕ ↦
        Real.Gamma (t n / 2 + ((n - k : ℕ) : ℝ)) /
          (((n - k)! : ℝ) * ((n - k : ℕ) : ℝ) ^ (t n / 2 - 1)))
      atTop (𝓝 1) := by
  have ht_bounds : ∀ᶠ n in atTop, 1 / 2 ≤ t n ∧ t n ≤ 2 := by
    have hmem : Set.Ioo (1 / 2 : ℝ) 2 ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [ht.eventually hmem] with n hn using ⟨hn.1.le, hn.2.le⟩
  have hlo : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n - k : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hnk : Tendsto (fun n : ℕ ↦ ((n - k : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b ↦
        ⟨b + k, fun n hn ↦ by omega⟩)
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n - k : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hnk
    simpa using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [ht_bounds, eventually_ge_atTop (k + 2)] with n ⟨ht0, ht1⟩ hn
    exact one_sub_inv_le_gamma_ratio (by linarith) (by linarith) (by omega)
  · filter_upwards [ht_bounds, eventually_ge_atTop (k + 1)] with n ⟨ht0, ht1⟩ hn
    have hm : 1 ≤ n - k := by omega
    have hm_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr hm
    rw [div_le_one (by positivity)]
    exact gamma_add_nat_le_factorial_mul_rpow (by linarith) (by linarith) hm

private lemma tendsto_sub_div_rpow_one {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 1)) (k : ℕ) :
    Tendsto (fun n : ℕ ↦
        ((n - k : ℕ) : ℝ) ^ (t n / 2 - 1) / (n : ℝ) ^ (t n / 2 - 1))
      atTop (𝓝 1) := by
  have ht_bounds : ∀ᶠ n in atTop, 1 / 2 ≤ t n ∧ t n ≤ 2 := by
    have hmem : Set.Ioo (1 / 2 : ℝ) 2 ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [ht.eventually hmem] with n hn using ⟨hn.1.le, hn.2.le⟩
  have hhi : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - k : ℕ) : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (k : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ ↦ (1 - (k : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 (1 - 0 : ℝ)⁻¹) :=
      (tendsto_const_nhds.sub h0).inv₀ (by norm_num)
    rw [sub_zero, inv_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [Nat.cast_sub (by omega)]
    field_simp [hn_pos.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [ht_bounds, eventually_ge_atTop (k + 1)] with n ⟨ht0, ht1⟩ hn
    have hm_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [← Real.div_rpow hm_pos.le hn_pos.le]
    have hle1 : ((n - k : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]; exact_mod_cast Nat.sub_le n k
    have hpos : 0 < ((n - k : ℕ) : ℝ) / (n : ℝ) := div_pos hm_pos hn_pos
    calc (1 : ℝ) = (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (t n / 2 - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hpos hle1 (by linarith)
  · filter_upwards [ht_bounds, eventually_ge_atTop (k + 1)] with n ⟨ht0, ht1⟩ hn
    have hm_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [← Real.div_rpow hm_pos.le hn_pos.le]
    have hle1 : ((n - k : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]; exact_mod_cast Nat.sub_le n k
    have hpos : 0 < ((n - k : ℕ) : ℝ) / (n : ℝ) := div_pos hm_pos hn_pos
    calc (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (t n / 2 - 1)
      _ ≤ (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hpos hle1 (by linarith)
      _ = (n : ℝ) / ((n - k : ℕ) : ℝ) := by
          rw [Real.rpow_neg_one, inv_div]

private lemma tendsto_rpow_mul_cltSummand {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 1)) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 - t n) / 2) * cltSummand (t n) n k) atTop
      (𝓝 ((1 / 2 : ℝ) ^ k / (k ! : ℝ) * Real.exp (-1 / 2))) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n ! : ℝ) ^ 2 / ((magicSquareCount n 2 : ℝ) * Real.sqrt n))
      atTop (𝓝 (Real.sqrt (Real.exp 1 / Real.pi))⁻¹) := by
    refine (tendsto_sqrt_mul_magicSquareBeta.inv₀ (by positivity)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [magicSquareBeta_def]
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hcnt : (magicSquareCount n 2 : ℝ) ≠ 0 := by
      exact_mod_cast (magicSquareCount_pos n 2).ne'
    field_simp [hsq.ne', hcnt]
  have h2 : Tendsto (fun n : ℕ ↦ (Real.Gamma (t n / 2))⁻¹) atTop
      (𝓝 (Real.Gamma (1 / 2))⁻¹) := by
    have hcont : ContinuousAt Real.Gamma (1 / 2) :=
      (Real.differentiableAt_Gamma (fun m ↦ by linarith)).continuousAt
    have hhalf : Tendsto (fun n : ℕ ↦ t n / 2) atTop (𝓝 (1 / 2 : ℝ)) := ht.div_const 2
    exact (hcont.tendsto.comp hhalf).inv₀ (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h3 : Tendsto (fun n : ℕ ↦ (t n) ^ k / ((2 : ℝ) ^ k * (k ! : ℝ))) atTop
      (𝓝 ((1 / 2 : ℝ) ^ k / (k ! : ℝ))) := by
    have h := (ht.pow k).div_const ((2 : ℝ) ^ k * (k ! : ℝ))
    convert h using 2
    rw [one_pow, one_div, inv_pow]; ring
  have h4 := tendsto_gamma_ratio_shifted ht k
  have h5 := tendsto_sub_div_rpow_one ht k
  have hprod := (((h1.mul h2).mul h3).mul h4).mul h5
  have hlim : (Real.sqrt (Real.exp 1 / Real.pi))⁻¹ * (Real.Gamma (1 / 2))⁻¹ *
      ((1 / 2 : ℝ) ^ k / (k ! : ℝ)) * 1 * 1 =
      (1 / 2 : ℝ) ^ k / (k ! : ℝ) * Real.exp (-1 / 2) := by
    rw [Real.Gamma_one_half_eq, Real.sqrt_div (Real.exp_pos 1).le, inv_div]
    have hsqrt_e : (Real.sqrt (Real.exp 1))⁻¹ = Real.exp (-1 / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_neg]; ring_nf
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hse : Real.sqrt (Real.exp 1) ≠ 0 := (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne'
    rw [← hsqrt_e]
    field_simp [hpi, hse]
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (k + 1),
    ht.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn htpos
  have hkn : k ≤ n := by omega
  have hm : 1 ≤ n - k := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcnt : (magicSquareCount n 2 : ℝ) ≠ 0 := by
    exact_mod_cast (magicSquareCount_pos n 2).ne'
  rw [cltSummand_of_le hkn, Real.sqrt_eq_rpow]
  have hpow : (1 - t n) / 2 + 1 / 2 + (t n / 2 - 1) = 0 := by ring
  have hpow2 : (n : ℝ) ^ ((1 - t n) / 2) * (n : ℝ) ^ (1 / 2 : ℝ) *
      (n : ℝ) ^ (t n / 2 - 1) = (n : ℝ) ^ (0 : ℝ) := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, hpow]
  rw [Real.rpow_zero] at hpow2
  have hnk_ne : ((n - k : ℕ) : ℝ) ^ (t n / 2 - 1) ≠ 0 :=
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _).ne'
  have hnsq_ne : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hnr_ne : (n : ℝ) ^ (t n / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hΓ_ne : Real.Gamma (t n / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hmul_ne : (n : ℝ) ^ ((1 - t n) / 2) =
      ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (t n / 2 - 1))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    linear_combination hpow2
  rw [hmul_ne]
  field_simp [hcnt, hΓ_ne, hnk_ne, hnsq_ne, hnr_ne]

/-- **Moment generating asymptotic (`main.tex` L354)**: for any sequence $t_n \to 1$,
$n^{(1 - t_n)/2} \mathbb{E}_n[t_n^{C(\mathcal{A}_n)}] \to 1$ as $n \to \infty$. -/
theorem tendsto_rpow_mul_integral_pow_totalComponents_two {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 - t n) / 2) *
      ∫ A, (t n) ^ totalComponents A ∂uniformMagicSquare n 2) atTop (𝓝 1) := by
  obtain ⟨C, _, hC⟩ := exists_bound_inv_sqrt_mul_magicSquareBeta
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      ‖(n : ℝ) ^ ((1 - t n) / 2) * cltSummand (t n) n k‖ ≤ C * ((k : ℝ) + 1) / (k ! : ℝ) := by
    have hmem : Set.Ioo (1 / 2 : ℝ) 2 ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [ht.eventually hmem, eventually_ge_atTop 1] with n ⟨ht0, ht1⟩ hn k
    exact cltSummand_majorant_bound ht0.le ht1.le hn (hC n hn)
  have hsum_bound : Summable fun k : ℕ ↦ C * ((k : ℝ) + 1) / (k ! : ℝ) := by
    simpa only [mul_div_assoc] using summable_add_one_div_factorial.mul_left C
  have hdct := tendsto_tsum_of_dominated_convergence hsum_bound
    (tendsto_rpow_mul_cltSummand ht) hbound
  have htsum_limit : (∑' k : ℕ, (1 / 2 : ℝ) ^ k / (k ! : ℝ) * Real.exp (-1 / 2)) = 1 := by
    have hexp := (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (1 / 2 : ℝ)).tsum_eq
    rw [tsum_mul_right, hexp, ← Real.exp_add]
    norm_num
  rw [htsum_limit] at hdct
  refine hdct.congr' ?_
  filter_upwards [ht.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n htpos
  rw [integral_pow_totalComponents_two htpos n, tsum_mul_left]

end GammaDominatedConvergence

/-! ### 3. MGF Convergence and Central Limit Theorem (`main.tex` L331–334, L369–378) -/

section CentralLimitTheorem

/-- Centered and scaled total number of irreducible components
$\frac{C(\mathcal{A}_n) - \frac{1}{2}\log n}{\sqrt{\frac{1}{2}\log n}}$ (`main.tex` L333). -/
noncomputable def centeredScaledTotalComponents (n : ℕ) (A : MagicSquare n 2) : ℝ :=
  ((totalComponents A : ℝ) - (1 / 2 : ℝ) * Real.log n) / Real.sqrt ((1 / 2 : ℝ) * Real.log n)

/-- Definitional unfolding of `centeredScaledTotalComponents`. -/
theorem centeredScaledTotalComponents_def (n : ℕ) (A : MagicSquare n 2) :
    centeredScaledTotalComponents n A =
      ((totalComponents A : ℝ) - (1 / 2 : ℝ) * Real.log n) /
        Real.sqrt ((1 / 2 : ℝ) * Real.log n) := by rfl

private lemma tendsto_exp_sub_one_sub_div_sq :
    Tendsto (fun x : ℝ ↦ (Real.exp x - 1 - x) / x ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min 1 ε, lt_min zero_lt_one hε, fun x hx0 hxdist ↦ ?_⟩
  have hxne : x ≠ 0 := hx0
  rw [Real.dist_eq, sub_zero] at hxdist
  have hx1 : |x| ≤ 1 := hxdist.le.trans (min_le_left _ _)
  have hxb := Real.exp_bound hx1 (n := 3) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add] at hxb
  norm_num [Nat.factorial] at hxb
  have hdiff : |(Real.exp x - 1 - x) / x ^ 2 - 1 / 2| =
      |Real.exp x - (1 + x + x ^ 2 / 2)| / |x| ^ 2 := by
    rw [← abs_pow, ← abs_div]
    congr 1
    field_simp [hxne]
    ring
  rw [Real.dist_eq, hdiff]
  have hx2pos : 0 < |x| ^ 2 := sq_pos_of_pos (abs_pos.mpr hxne)
  rw [div_lt_iff₀ hx2pos]
  calc |Real.exp x - (1 + x + x ^ 2 / 2)|
    _ ≤ |x| ^ 3 * (2 / 9 : ℝ) := hxb
    _ = |x| * |x| ^ 2 * (2 / 9 : ℝ) := by rw [pow_succ']
    _ < ε * |x| ^ 2 := by
        have hlt : |x| < ε := hxdist.trans_le (min_le_right _ _)
        nlinarith

/-- **MGF convergence (`main.tex` L369–377)**: for every $s \in \mathbb{R}$,
$\mathbb{E}_n[\exp(s \cdot \mathrm{centeredScaledTotalComponents}(n, \mathcal{A}_n))]
\to e^{s^2 / 2}$. -/
theorem tendsto_integral_exp_centeredScaledTotalComponents (s : ℝ) :
    Tendsto (fun n : ℕ ↦
        ∫ A, Real.exp (s * centeredScaledTotalComponents n A) ∂uniformMagicSquare n 2)
      atTop (𝓝 (Real.exp (s ^ 2 / 2))) := by
  let μ (n : ℕ) : ℝ := (1 / 2 : ℝ) * Real.log n
  let σ (n : ℕ) : ℝ := Real.sqrt (μ n)
  let t (n : ℕ) : ℝ := if 2 ≤ n then Real.exp (s / σ n) else 1
  have hμ_top : Tendsto μ atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  have hσ_top : Tendsto σ atTop atTop := Real.tendsto_sqrt_atTop.comp hμ_top
  have hu_zero : Tendsto (fun n : ℕ ↦ s / σ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hσ_top
  have ht_one : Tendsto t atTop (𝓝 1) := by
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (s / σ n)) atTop (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp hu_zero
    rw [Real.exp_zero] at hexp
    exact hexp.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ (ite_eq_left hn).symm)
  have hpart1 := tendsto_rpow_mul_integral_pow_totalComponents_two ht_one
  have hquad : Tendsto (fun n : ℕ ↦ μ n * (t n - 1 - s / σ n)) atTop (𝓝 (s ^ 2 / 2)) := by
    by_cases hs : s = 0
    · subst hs
      have h0 : (fun n : ℕ ↦ μ n * (t n - 1 - 0 / σ n)) = fun _ ↦ (0 : ℝ) := by
        ext n; dsimp only [t]; simp
      rw [h0, show (0 : ℝ) ^ 2 / 2 = 0 by norm_num]
      exact tendsto_const_nhds
    · have hu_nhds : Tendsto (fun n : ℕ ↦ s / σ n) atTop (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hu_zero, ?_⟩
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hσpos : 0 < σ n := Real.sqrt_pos.mpr (by positivity)
        exact div_ne_zero hs hσpos.ne'
      have hratio := (tendsto_exp_sub_one_sub_div_sq.comp hu_nhds).const_mul (s ^ 2)
      rw [show s ^ 2 * (1 / 2 : ℝ) = s ^ 2 / 2 by ring] at hratio
      refine hratio.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hμpos : 0 < μ n := by positivity
      have hσpos : 0 < σ n := Real.sqrt_pos.mpr hμpos
      have hσsq : σ n ^ 2 = μ n := Real.sq_sqrt hμpos.le
      dsimp only [t, Function.comp_apply]
      rw [ite_eq_left hn]
      field_simp [hs, hσpos.ne']
      rw [hσsq]; ring
  have hpart2 : Tendsto (fun n : ℕ ↦ Real.exp (μ n * (t n - 1 - s / σ n))) atTop
      (𝓝 (Real.exp (s ^ 2 / 2))) := (Real.continuous_exp.tendsto _).comp hquad
  have hmul := hpart2.mul hpart1
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hμpos : 0 < μ n := by positivity
  have hσpos : 0 < σ n := Real.sqrt_pos.mpr hμpos
  have hσsq : σ n ^ 2 = μ n := Real.sq_sqrt hμpos.le
  have hrew (A : MagicSquare n 2) :
      Real.exp (s * centeredScaledTotalComponents n A) =
        Real.exp (-s * σ n) * (t n) ^ totalComponents A := by
    rw [centeredScaledTotalComponents_def]
    dsimp only [t, μ, σ]
    rw [ite_eq_left hn, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    have hmul_eq : s * (((totalComponents A : ℝ) - (1 / 2 : ℝ) * Real.log n) /
          Real.sqrt ((1 / 2 : ℝ) * Real.log n)) =
        -s * Real.sqrt ((1 / 2 : ℝ) * Real.log n) +
          (totalComponents A : ℝ) * (s / Real.sqrt ((1 / 2 : ℝ) * Real.log n)) := by
      have hsqrt : Real.sqrt ((1 / 2 : ℝ) * Real.log n) ^ 2 = (1 / 2 : ℝ) * Real.log n :=
        Real.sq_sqrt hμpos.le
      have hσne : Real.sqrt ((1 / 2 : ℝ) * Real.log n) ≠ 0 := hσpos.ne'
      apply mul_right_cancel₀ hσne
      calc s * (((totalComponents A : ℝ) - (1 / 2 : ℝ) * Real.log n) /
              Real.sqrt ((1 / 2 : ℝ) * Real.log n)) * Real.sqrt ((1 / 2 : ℝ) * Real.log n)
        _ = s * (totalComponents A : ℝ) - s * ((1 / 2 : ℝ) * Real.log n) := by
            rw [mul_assoc, div_mul_cancel₀ _ hσne]; ring
        _ = s * (totalComponents A : ℝ) - s * Real.sqrt ((1 / 2 : ℝ) * Real.log n) ^ 2 := by
            rw [hsqrt]
        _ = (-s * Real.sqrt ((1 / 2 : ℝ) * Real.log n) +
              (totalComponents A : ℝ) * (s / Real.sqrt ((1 / 2 : ℝ) * Real.log n))) *
              Real.sqrt ((1 / 2 : ℝ) * Real.log n) := by
            simp only [add_mul, mul_assoc, div_mul_cancel₀ _ hσne]; ring
    exact hmul_eq
  simp_rw [hrew, integral_const_mul]
  have hrpow : (n : ℝ) ^ ((1 - t n) / 2) = Real.exp (μ n * (1 - t n)) := by
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [Real.rpow_def_of_pos hn_pos]
    congr 1; dsimp only [μ]; ring
  rw [hrpow, ← mul_assoc, ← Real.exp_add]
  congr 2
  calc μ n * (t n - 1 - s / σ n) + μ n * (1 - t n)
    _ = -μ n * (s / σ n) := by ring
    _ = -(σ n ^ 2) * (s / σ n) := by rw [hσsq]
    _ = -s * σ n := by field_simp [hσpos.ne']

private lemma integrable_uniformMagicSquare (n r : ℕ) (f : MagicSquare n r → ℝ) :
    Integrable f (uniformMagicSquare n r) := by
  rw [uniformMagicSquare_def, ← Finset.coe_univ]
  exact Finset.integrable_uniformOn_finset (Finset.univ : Finset (MagicSquare n r)) f

private lemma isTightMeasureSet_centeredScaledTotalComponents :
    IsTightMeasureSet (Set.range fun n ↦
      (uniformMagicSquare n 2).map (centeredScaledTotalComponents n)) := by
  have hpos := tendsto_integral_exp_centeredScaledTotalComponents 1
  have hneg := tendsto_integral_exp_centeredScaledTotalComponents (-1)
  let C : ℝ := Real.exp ((1 : ℝ) ^ 2 / 2) + Real.exp ((-1 : ℝ) ^ 2 / 2) + 1
  have hC : 0 < C := by positivity
  have hev : ∀ᶠ n in atTop,
      ∫ A, |centeredScaledTotalComponents n A| ∂uniformMagicSquare n 2 ≤ C := by
    have h1 := hpos.eventually
      (Iio_mem_nhds
        (lt_add_of_pos_right (Real.exp ((1 : ℝ) ^ 2 / 2)) (by norm_num : (0 : ℝ) < 1 / 2)))
    have h2 := hneg.eventually
      (Iio_mem_nhds
        (lt_add_of_pos_right (Real.exp ((-1 : ℝ) ^ 2 / 2)) (by norm_num : (0 : ℝ) < 1 / 2)))
    filter_upwards [h1, h2] with n hn1 hn2
    have hi1 : Integrable (fun A ↦ Real.exp (1 * centeredScaledTotalComponents n A))
        (uniformMagicSquare n 2) := integrable_uniformMagicSquare n 2 _
    have hi2 : Integrable (fun A ↦ Real.exp ((-1) * centeredScaledTotalComponents n A))
        (uniformMagicSquare n 2) := integrable_uniformMagicSquare n 2 _
    have hiabs : Integrable (fun A ↦ |centeredScaledTotalComponents n A|)
        (uniformMagicSquare n 2) := integrable_uniformMagicSquare n 2 _
    have hle : ∀ A : MagicSquare n 2, |centeredScaledTotalComponents n A| ≤
        Real.exp (1 * centeredScaledTotalComponents n A) +
          Real.exp ((-1) * centeredScaledTotalComponents n A) := fun A ↦ by
      have ha : centeredScaledTotalComponents n A ≤
          Real.exp (1 * centeredScaledTotalComponents n A) := by
        rw [one_mul]
        linarith [Real.add_one_le_exp (centeredScaledTotalComponents n A)]
      have hb : -centeredScaledTotalComponents n A ≤
          Real.exp ((-1) * centeredScaledTotalComponents n A) := by
        rw [neg_one_mul]
        linarith [Real.add_one_le_exp (-centeredScaledTotalComponents n A)]
      rcases le_total 0 (centeredScaledTotalComponents n A) with h | h
      · rw [abs_of_nonneg h]; linarith [Real.exp_pos ((-1) * centeredScaledTotalComponents n A)]
      · rw [abs_of_nonpos h]; linarith [Real.exp_pos (1 * centeredScaledTotalComponents n A)]
    calc ∫ A, |centeredScaledTotalComponents n A| ∂uniformMagicSquare n 2
      _ ≤ ∫ A, Real.exp (1 * centeredScaledTotalComponents n A) +
            Real.exp ((-1) * centeredScaledTotalComponents n A) ∂uniformMagicSquare n 2 :=
          integral_mono hiabs (hi1.add hi2) hle
      _ = (∫ A, Real.exp (1 * centeredScaledTotalComponents n A) ∂uniformMagicSquare n 2) +
            (∫ A, Real.exp ((-1) * centeredScaledTotalComponents n A) ∂uniformMagicSquare n 2) :=
          integral_add hi1 hi2
      _ ≤ C := by dsimp only [C]; linarith
  refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt ?_
  have hbound : ∀ᶠ r : ℝ in atTop,
      limsup (fun n ↦ ((uniformMagicSquare n 2).map (centeredScaledTotalComponents n))
        {x | r < ‖x‖}) atTop ≤ ENNReal.ofReal (C / r) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hev] with n hn
    have hX : AEMeasurable (centeredScaledTotalComponents n) (uniformMagicSquare n 2) :=
      (measurable_of_finite _).aemeasurable
    have hset : MeasurableSet {x : ℝ | r < ‖x‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    rw [Measure.map_apply_of_aemeasurable hX hset]
    have hsub : centeredScaledTotalComponents n ⁻¹' {x : ℝ | r < ‖x‖} ⊆
        {A | r ≤ |centeredScaledTotalComponents n A|} := fun A hA ↦ by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Real.norm_eq_abs] at hA ⊢
      exact hA.le
    have hiabs : Integrable (fun A ↦ |centeredScaledTotalComponents n A|)
        (uniformMagicSquare n 2) := integrable_uniformMagicSquare n 2 _
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
      hiabs r
    have hreal : (uniformMagicSquare n 2).real {A | r ≤ |centeredScaledTotalComponents n A|} ≤
        C / r := by
      rw [le_div_iff₀ hr, mul_comm]
      exact hmarkov.trans hn
    calc uniformMagicSquare n 2 (centeredScaledTotalComponents n ⁻¹' {x : ℝ | r < ‖x‖})
      _ ≤ uniformMagicSquare n 2 {A | r ≤ |centeredScaledTotalComponents n A|} :=
          measure_mono hsub
      _ = ENNReal.ofReal ((uniformMagicSquare n 2).real
            {A | r ≤ |centeredScaledTotalComponents n A|}) :=
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (C / r) := ENNReal.ofReal_le_ofReal hreal
  have htend : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (C / r)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_const_nhds.div_atTop tendsto_id)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
    (Eventually.of_forall fun _ ↦ bot_le) hbound

/-- **Theorem (`main.tex` L331–334, repaired for `r = 2`)**: the centered and scaled total
component count $\frac{C(\mathcal{A}_n) - \frac{1}{2}\log n}{\sqrt{\frac{1}{2}\log n}}$ of
$\mathcal{A}_n \sim \mathrm{Uniform}(\mathcal{M}(n, 2))$ converges in distribution to the standard
normal distribution $\mathrm{N}(0, 1)$. -/
theorem tendstoInDistribution_centeredScaledTotalComponents :
    TendstoInDistribution centeredScaledTotalComponents atTop id
      (fun n ↦ uniformMagicSquare n 2) (gaussianReal 0 1) := by
  have hX : ∀ n, AEMeasurable (centeredScaledTotalComponents n) (uniformMagicSquare n 2) :=
    fun n ↦ (measurable_of_finite _).aemeasurable
  refine tendstoInDistribution_of_isTightMeasureSet_of_subseq hX aemeasurable_id
    isTightMeasureSet_centeredScaledTotalComponents fun ψ ρ hψ_mono hψ_lim ↦ ?_
  rw [Measure.map_id]
  have hmgf_eq : mgf id (gaussianReal 0 1) = mgf id (ρ : Measure ℝ) := by
    ext s
    rw [mgf_id_gaussianReal]
    simp only [zero_mul, NNReal.coe_one, one_mul, zero_add]
    let g : ℝ → ℝ≥0 := fun x ↦ ⟨Real.exp (s * x), (Real.exp_pos _).le⟩
    have hg_coe (x : ℝ) : (g x : ℝ≥0∞) = ENNReal.ofReal (Real.exp (s * x)) :=
      (@ENNReal.ofReal_coe_nnreal (g x)).symm
    have hg_cont : Continuous g :=
      Continuous.subtype_mk (Real.continuous_exp.comp (continuous_const.mul continuous_id)) _
    have hμs : Tendsto (fun k ↦ (((uniformMagicSquare (ψ k) 2).map
          (centeredScaledTotalComponents (ψ k))).toProbabilityMeasure).toFiniteMeasure)
        atTop (𝓝 ρ.toFiniteMeasure) :=
      (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto ρ).comp hψ_lim
    let M : ℝ≥0 := ⟨Real.exp ((2 * s) ^ 2 / 2) + 1, by positivity⟩
    have hC_sq : ∀ᶠ k in atTop, ∫⁻ x, (g x : ℝ≥0∞) ^ 2 ∂
        (((uniformMagicSquare (ψ k) 2).map
          (centeredScaledTotalComponents (ψ k))).toProbabilityMeasure.toFiniteMeasure :
          Measure ℝ) ≤ M := by
      have h2s := (tendsto_integral_exp_centeredScaledTotalComponents (2 * s)).comp
        hψ_mono.tendsto_atTop
      filter_upwards [h2s.eventually (Iio_mem_nhds (lt_add_one _))] with k hk
      have hmap : ∫⁻ x, (g x : ℝ≥0∞) ^ 2 ∂
            ((uniformMagicSquare (ψ k) 2).map (centeredScaledTotalComponents (ψ k))) =
          ∫⁻ A, ENNReal.ofReal (Real.exp (2 * s * centeredScaledTotalComponents (ψ k) A))
            ∂uniformMagicSquare (ψ k) 2 := by
        rw [lintegral_map' (by fun_prop) (hX (ψ k))]
        refine lintegral_congr fun A ↦ ?_
        rw [hg_coe, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
        congr 2; push_cast; ring
      have hi2s : Integrable (fun A ↦ Real.exp (2 * s * centeredScaledTotalComponents (ψ k) A))
          (uniformMagicSquare (ψ k) 2) := integrable_uniformMagicSquare (ψ k) 2 _
      change ∫⁻ x, (g x : ℝ≥0∞) ^ 2 ∂
          ((uniformMagicSquare (ψ k) 2).map (centeredScaledTotalComponents (ψ k))) ≤ M
      rw [hmap,
        ← ofReal_integral_eq_lintegral_ofReal hi2s (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact (ENNReal.ofReal_le_ofReal hk.le).trans_eq (@ENNReal.ofReal_coe_nnreal M)
    have hlint := TauCeti.tendsto_lintegral_of_sq_bound hg_cont hμs hC_sq
    have hmap_k (k : ℕ) : ∫⁻ x, (g x : ℝ≥0∞) ∂
          (((uniformMagicSquare (ψ k) 2).map
            (centeredScaledTotalComponents (ψ k))).toProbabilityMeasure.toFiniteMeasure :
            Measure ℝ) =
        ENNReal.ofReal (∫ A, Real.exp (s * centeredScaledTotalComponents (ψ k) A)
          ∂uniformMagicSquare (ψ k) 2) := by
      change ∫⁻ x, (g x : ℝ≥0∞) ∂
          ((uniformMagicSquare (ψ k) 2).map (centeredScaledTotalComponents (ψ k))) = _
      rw [lintegral_map' (by fun_prop) (hX (ψ k))]
      have his : Integrable (fun A ↦ Real.exp (s * centeredScaledTotalComponents (ψ k) A))
          (uniformMagicSquare (ψ k) 2) := integrable_uniformMagicSquare (ψ k) 2 _
      rw [ofReal_integral_eq_lintegral_ofReal his (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      refine lintegral_congr fun A ↦ ?_
      exact hg_coe _
    have hlhs : Tendsto (fun k ↦ ∫⁻ x, (g x : ℝ≥0∞) ∂
          (((uniformMagicSquare (ψ k) 2).map
            (centeredScaledTotalComponents (ψ k))).toProbabilityMeasure.toFiniteMeasure :
            Measure ℝ))
        atTop (𝓝 (ENNReal.ofReal (Real.exp (s ^ 2 / 2)))) := by
      simp_rw [hmap_k]
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        ((tendsto_integral_exp_centeredScaledTotalComponents s).comp hψ_mono.tendsto_atTop)
    have hρ_lint : ∫⁻ x, (g x : ℝ≥0∞) ∂(ρ : Measure ℝ) = ENNReal.ofReal (Real.exp (s ^ 2 / 2)) :=
      tendsto_nhds_unique hlint hlhs
    have hρ_int : Integrable (fun x : ℝ ↦ Real.exp (s * x)) (ρ : Measure ℝ) := by
      refine ⟨by fun_prop, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      have heq : (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (s * x))) = fun x ↦ (g x : ℝ≥0∞) :=
        funext fun x ↦ (hg_coe x).symm
      change ∫⁻ x, ENNReal.ofReal (Real.exp (s * x)) ∂(ρ : Measure ℝ) < ∞
      rw [heq, hρ_lint]
      exact ENNReal.ofReal_lt_top
    have hofReal : ENNReal.ofReal (mgf id (ρ : Measure ℝ) s) =
        ENNReal.ofReal (Real.exp (s ^ 2 / 2)) := by
      rw [mgf]
      simp only [id_eq]
      rw [ofReal_integral_eq_lintegral_ofReal hρ_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      have heq : (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (s * x))) = fun x ↦ (g x : ℝ≥0∞) :=
        funext fun x ↦ (hg_coe x).symm
      rw [heq, hρ_lint]
    exact ((ENNReal.ofReal_eq_ofReal_iff mgf_nonneg (Real.exp_pos _).le).mp hofReal).symm
  have hmem : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
    rw [integrableExpSet_id_gaussianReal, interior_univ]; trivial
  exact (TauCeti.Measure.ext_of_mgf hmem (Eventually.of_forall fun s ↦ congrFun hmgf_eq s)).symm

end CentralLimitTheorem

end Papers.arxiv_2410_10334.MagicSquare

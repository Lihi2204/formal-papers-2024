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

public import Papers.arxiv_2410_10334.MagicSquareGenerating

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Poissonized Random Magical Squares (`r = 2`), Conditional Poisson Law, and Logarithmic Condition

Formalizes the analytic and probabilistic results of Section 2 (`\label{cycleindexm3}` analytic
sum, Section 2 Proposition, equation L206 conditional-Poisson law, and Definition `\label{log}`
witness for $r = 2$) of Souvik Ray, *Component Spectrum of Large Sparse Uniformly Random Magical
Squares* (`arXiv:2410.10334v1`). All results are proved under standard Lean axioms.

## Main declarations

* `\label{cycleindexm3}` (analytic): `MagicSquare.hasSum_magicSquareCount_two_div_sq_factorial`.
* Section 2 Proposition (Poissonized $r = 2$ mixture):
  `MagicSquare.poissonizedMagicSquareSizePMF`, `MagicSquare.poissonizedMagicSquareMeasure`,
  `MagicSquare.isProbabilityMeasure_poissonizedMagicSquareMeasure`,
  `MagicSquare.poissonizedMagicSquareMeasure_real_fst`,
  `MagicSquare.poissonizedMagicSquareMeasure_cond_fst_eq`,
  `MagicSquare.hasLaw_pi_componentCount_poissonizedMagicSquareMeasure`,
  `MagicSquare.hasLaw_componentCount_poissonizedMagicSquareMeasure`,
  `MagicSquare.iIndepFun_componentCount_poissonizedMagicSquareMeasure`.
* General conditional-Poisson identity (L206) and Logarithmic Condition (`\label{log}`, L207):
  `MagicSquare.cond_infinitePi_poissonMeasure_eq_uniformMagicSquare`,
  `MagicSquare.magicSquareTwo_satisfiesLogarithmicCondition`.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.10334v1`, Section 2):

* Equation `\label{cycleindexm3}` (analytic sum for $x \in (-1, 1)$):
  `hasSum_magicSquareCount_two_div_sq_factorial`.
* Section 2 Proposition (L185–189): `poissonizedMagicSquareSizePMF`,
  `poissonizedMagicSquareMeasure`, `isProbabilityMeasure_poissonizedMagicSquareMeasure`,
  `poissonizedMagicSquareMeasure_real_fst`, `poissonizedMagicSquareMeasure_cond_fst_eq`,
  `hasLaw_pi_componentCount_poissonizedMagicSquareMeasure`,
  `hasLaw_componentCount_poissonizedMagicSquareMeasure`,
  `iIndepFun_componentCount_poissonizedMagicSquareMeasure`.
* Conditional-Poisson identity (L206):
  `cond_infinitePi_poissonMeasure_eq_uniformMagicSquare`.
* Logarithmic condition for $r = 2$ (L207): `magicSquareTwo_satisfiesLogarithmicCondition`.

## Formalization Notes

* **`main.tex` L188 (Section 2 Proposition, `arXiv:2410.10334v1`)**: The proposition statement
  writes $\mathcal{A} \mid (N_x = n) \sim \mathrm{Uniform}(\mathcal{M}(n, r))$ with a free
  parameter `r` and indexes the family as $\{\chi_i(\mathcal{A}) : n \ge 1\}$ (misprinting `i` as
  `n`). Both the size distribution $\mathbb{P}_x(n) = (1-x)^{1/2} e^{-x/2} H(n, 2) x^n / (n!)^2$
  and the proof (`\label{eq2}`, L198–202) fix `r = 2` and index over $i \ge 1$. We formalize the
  repaired statement with `r = 2` and index `i : ℕ+`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Finset Graph Matrix NNReal Nat PowerSeries Topology

namespace Papers.arxiv_2410_10334.MagicSquare

/-! ### 1. Analytic Generating Function for `r = 2` -/

section AnalyticRTwo

private lemma binomialSeries_neg_half_eq_exp_log :
    PowerSeries.rescale (-1 : ℚ) (PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ)) =
      (PowerSeries.exp ℚ).subst
        (PowerSeries.mk fun n ↦ if 1 ≤ n then (1 / 2 : ℚ) * (1 / (n : ℚ)) else 0) := by
  let B : PowerSeries ℚ := PowerSeries.rescale (-1 : ℚ) (PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ))
  let g : PowerSeries ℚ := PowerSeries.mk fun n ↦ if 1 ≤ n then (1 / 2 : ℚ) * (1 / (n : ℚ)) else 0
  have hB0 : PowerSeries.constantCoeff B = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      PowerSeries.binomialSeries_coeff]
    simp
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp
  have h1X_dB : (1 - PowerSeries.X) * d⁄dX B = PowerSeries.C (1 / 2 : ℚ) * B := by
    have hdb := PowerSeries.derivative_binomialSeries (R := ℚ) (-1 / 2 : ℚ)
    have hres := congrArg (PowerSeries.rescale (-1 : ℚ)) hdb
    have hderiv_res : d⁄dX B = -(PowerSeries.rescale (-1 : ℚ)
        (d⁄dX (PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ)))) := by
      ext n; rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, map_neg,
        PowerSeries.coeff_rescale, PowerSeries.coeff_derivative]
      rw [pow_succ]; ring
    have h1X : PowerSeries.rescale (-1 : ℚ) (1 + PowerSeries.X) = 1 - PowerSeries.X := by
      ext n; rw [PowerSeries.coeff_rescale, map_sub, map_add, PowerSeries.coeff_one,
        PowerSeries.coeff_X]
      cases n with
      | zero => simp
      | succ m => cases m <;> simp
    have hresC : PowerSeries.rescale (-1 : ℚ) (PowerSeries.C (-1 / 2 : ℚ)) =
        PowerSeries.C (-1 / 2 : ℚ) := by
      ext n; rw [PowerSeries.coeff_rescale]; cases n <;> simp
    rw [map_mul, map_mul, h1X, hresC] at hres
    rw [hderiv_res, mul_neg, hres, ← neg_mul, ← map_neg, show -(-1 / 2 : ℚ) = 1 / 2 by norm_num]
  have hdg : (1 - PowerSeries.X) * d⁄dX g = PowerSeries.C (1 / 2 : ℚ) := by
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
      have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hm2 : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      push_cast; field_simp [hm1, hm2]; ring
  have h1X_unit : (1 - PowerSeries.X : PowerSeries ℚ) * PowerSeries.mk (fun _ ↦ (1 : ℚ)) = 1 := by
    ext n; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk]
    cases n with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ m => simp [PowerSeries.coeff_succ_X_mul]
  have hdB_eq : d⁄dX B = B * d⁄dX g := by
    have h1 : (1 - PowerSeries.X) * (d⁄dX B) = (1 - PowerSeries.X) * (B * d⁄dX g) := by
      rw [h1X_dB, mul_left_comm, hdg, mul_comm]
    calc d⁄dX B = (PowerSeries.mk (fun _ ↦ (1 : ℚ)) * (1 - PowerSeries.X)) * d⁄dX B := by
          rw [mul_comm (PowerSeries.mk _), h1X_unit, one_mul]
      _ = PowerSeries.mk (fun _ ↦ (1 : ℚ)) * ((1 - PowerSeries.X) * d⁄dX B) := by ring
      _ = PowerSeries.mk (fun _ ↦ (1 : ℚ)) * ((1 - PowerSeries.X) * (B * d⁄dX g)) := by rw [h1]
      _ = (PowerSeries.mk (fun _ ↦ (1 : ℚ)) * (1 - PowerSeries.X)) * (B * d⁄dX g) := by ring
      _ = B * d⁄dX g := by rw [mul_comm (PowerSeries.mk _), h1X_unit, one_mul]
  have hg_neg : PowerSeries.constantCoeff (-g) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_neg,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hg0, neg_zero]
  have hsng := PowerSeries.HasSubst.of_constantCoeff_zero' hg_neg
  have hc0 : PowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst (-g)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_subst' hsng]
    have ht (d : ℕ) : PowerSeries.coeff d (PowerSeries.exp ℚ) • PowerSeries.coeff 0 ((-g) ^ d) =
        if d = 0 then 1 else 0 := by
      cases d with
      | zero => simp
      | succ m =>
        rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
        simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hg_neg]
    rw [finsum_congr ht, finsum_eq_single _ 0 (fun d hd ↦ ite_eq_right hd), ite_eq_left rfl]
  have hprod : B * (PowerSeries.exp ℚ).subst (-g) = 1 := by
    refine PowerSeries.derivative.ext ?_ (by rw [map_mul, hB0, hc0, mul_one, map_one])
    rw [Derivation.leibniz, PowerSeries.derivative_subst hsng, PowerSeries.derivative_exp,
      hdB_eq, Derivation.map_neg, Derivation.map_one_eq_zero]
    simp only [smul_eq_mul]; ring
  have hinv : (PowerSeries.exp ℚ).subst (-g) * (PowerSeries.exp ℚ).subst g = 1 := by
    rw [← exp_subst_add_zero hg_neg hg0, neg_add_cancel, PowerSeries.subst_zero_eq_C_constantCoeff,
      PowerSeries.constantCoeff_exp, map_one]; simp
  calc B = B * ((PowerSeries.exp ℚ).subst (-g) * (PowerSeries.exp ℚ).subst g) := by
        rw [hinv, mul_one]
    _ = (B * (PowerSeries.exp ℚ).subst (-g)) * (PowerSeries.exp ℚ).subst g := by ring
    _ = (PowerSeries.exp ℚ).subst g := by rw [hprod, one_mul]

private lemma magicSquareCount_two_coeff_eq_conv (n : ℕ) :
    ((magicSquareCount n 2 : ℚ) / ((n ! : ℚ) ^ 2)) =
      ∑ p ∈ Finset.antidiagonal n,
        ((1 / 2 : ℚ) ^ p.1 / (p.1 ! : ℚ)) * ((-1 : ℚ) ^ p.2 * Ring.choose (-1 / 2 : ℚ) p.2) := by
  have hseries :
      PowerSeries.mk (fun m ↦ (magicSquareCount m 2 : ℚ) / ((m ! : ℚ) ^ 2)) =
        (PowerSeries.exp ℚ).subst (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X) *
          PowerSeries.rescale (-1 : ℚ) (PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ)) := by
    have h1 := magicSquareCycleIndexSeries_two_eq ℚ (fun _ ↦ 1)
    have h2 : magicSquareCycleIndexSeries ℚ 2 (fun _ ↦ 1) =
        PowerSeries.mk (fun m ↦ (magicSquareCount m 2 : ℚ) / ((m ! : ℚ) ^ 2)) := by
      ext m; rw [coeff_magicSquareCycleIndexSeries, PowerSeries.coeff_mk]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, one_pow, Finset.prod_const_one,
        Finset.sum_const, Finset.card_univ, ← magicSquareCount_def, nsmul_eq_mul, mul_one,
        one_div_mul_eq_div]
    rw [h2] at h1
    rw [h1, binomialSeries_neg_half_eq_exp_log, ← exp_subst_add_zero]
    · congr 1; ext m; rw [map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      rcases m with _ | _ | k
      · simp
      · simp; ring
      · simp [show 2 ≤ k + 2 by omega, show 1 ≤ k + 2 by omega]
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X]; simp
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp
  have hcoeff := congrArg (PowerSeries.coeff n) hseries
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul] at hcoeff
  rw [hcoeff]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hexp : PowerSeries.coeff p.1
        ((PowerSeries.exp ℚ).subst (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X)) =
      (1 / 2 : ℚ) ^ p.1 / (p.1 ! : ℚ) := by
    have h0 : PowerSeries.constantCoeff (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X]; simp
    rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' h0)]
    have ht (d : ℕ) : PowerSeries.coeff d (PowerSeries.exp ℚ) •
        PowerSeries.coeff p.1 ((PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X) ^ d) =
        if d = p.1 then (1 / 2 : ℚ) ^ p.1 / (p.1 ! : ℚ) else 0 := by
      rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_exp,
        Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
      by_cases h : d = p.1
      · subst h; simp; ring
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
    rw [finsum_congr ht, finsum_eq_single _ p.1 (fun d hd ↦ ite_eq_right hd), ite_eq_left rfl]
  rw [hexp, PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one]

/-- **Equation `\label{cycleindexm3}` (analytic sum)**: for every $x \in (-1, 1)$,
$\sum_{n \ge 0} \frac{H(n, 2)}{(n!)^2} x^n = \sqrt{\frac{e^x}{1 - x}}$. -/
theorem hasSum_magicSquareCount_two_div_sq_factorial {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ ((magicSquareCount n 2 : ℝ) / ((n ! : ℝ) ^ 2)) * x ^ n)
      (Real.sqrt (Real.exp x / (1 - x))) := by
  obtain ⟨hx1, hx2⟩ := Set.mem_Ioo.mp hx
  have h1x : 0 < 1 - x := by linarith
  let f (n : ℕ) : ℝ := ((1 / 2 : ℝ) ^ n / (n ! : ℝ)) * x ^ n
  let g (n : ℕ) : ℝ := ((-1 : ℝ) ^ n * Ring.choose (-1 / 2 : ℝ) n) * x ^ n
  have hf_has : HasSum f (Real.exp (x / 2)) := by
    have h := Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (x / 2)
    refine h.congr_fun fun n ↦ ?_
    dsimp only [f]; rw [div_pow, div_pow, one_pow]; ring
  have hf_norm : Summable fun n ↦ ‖f n‖ := by
    have h := (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (|x| / 2)).summable
    refine h.congr fun n ↦ ?_
    dsimp only [f]; rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), Nat.abs_cast (n !)]
    norm_num [div_pow]; ring
  have hg_has : HasSum g ((1 - x) ^ (-1 / 2 : ℝ)) := by
    have hball : HasFPowerSeriesOnBall (fun y : ℝ ↦ (1 + y) ^ (-1 / 2 : ℝ))
        (binomialSeries ℝ (-1 / 2 : ℝ)) 0 1 := Real.one_add_rpow_hasFPowerSeriesOnBall_zero
    have hmem : -x ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_neg, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
      exact abs_lt.mpr ⟨hx1, hx2⟩
    have h := hball.hasSum hmem
    simp only [zero_add, sub_eq_add_neg] at h ⊢
    refine h.congr_fun fun n ↦ ?_
    rw [binomialSeries_apply]
    have hprod_neg : (List.ofFn fun _ : Fin n ↦ -x).prod = (-x) ^ n := by simp
    rw [hprod_neg, smul_eq_mul]
    dsimp only [g]; rw [show (-x) ^ n = (-1 : ℝ) ^ n * x ^ n by rw [← mul_pow, neg_one_mul]]; ring
  have hg_norm : Summable fun n ↦ ‖g n‖ := by
    have hball : HasFPowerSeriesOnBall (fun y : ℝ ↦ (1 + y) ^ (-1 / 2 : ℝ))
        (binomialSeries ℝ (-1 / 2 : ℝ)) 0 1 := Real.one_add_rpow_hasFPowerSeriesOnBall_zero
    have hmem : -|x| ∈ Metric.eball (0 : ℝ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_neg, Real.eNorm_eq_ofReal_abs, abs_abs,
        ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
      exact abs_lt.mpr ⟨hx1, hx2⟩
    have h := (hball.hasSum hmem).summable
    have hpos_coeff (n : ℕ) : 0 ≤ (-1 : ℝ) ^ n * Ring.choose (-1 / 2 : ℝ) n := by
      induction n with
      | zero => simp
      | succ m ih =>
        have hrec : ((m + 1 : ℕ) : ℝ) * Ring.choose (-1 / 2 : ℝ) (m + 1) =
            (-1 / 2 - (m : ℝ)) * Ring.choose (-1 / 2 : ℝ) m := by
          have h1 := Ring.descPochhammer_eq_factorial_smul_choose (-1 / 2 : ℝ) (m + 1)
          have h2 := Ring.descPochhammer_eq_factorial_smul_choose (-1 / 2 : ℝ) m
          have h3 : (descPochhammer ℤ (m + 1)).smeval (-1 / 2 : ℝ) =
              (descPochhammer ℤ m).smeval (-1 / 2 : ℝ) * (-1 / 2 - (m : ℝ)) := by
            rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
              Polynomial.smeval_X, Polynomial.smeval_natCast]; simp
          rw [h1, h2, Nat.factorial_succ, nsmul_eq_mul, nsmul_eq_mul] at h3
          push_cast at h3 ⊢
          have hm0 : ((m ! : ℕ) : ℝ) ≠ 0 := by positivity
          apply mul_left_cancel₀ hm0; linarith
        have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hstep : (-1 : ℝ) ^ (m + 1) * Ring.choose (-1 / 2 : ℝ) (m + 1) =
            (((m : ℝ) + 1 / 2) / ((m + 1 : ℕ) : ℝ)) *
              ((-1 : ℝ) ^ m * Ring.choose (-1 / 2 : ℝ) m) := by
          rw [pow_succ]; field_simp [hm1.ne']; linarith
        rw [hstep]; exact mul_nonneg (by positivity) ih
    refine h.congr fun n ↦ ?_
    rw [binomialSeries_apply]
    have hprod_abs : (List.ofFn fun _ : Fin n ↦ -|x|).prod = (-|x|) ^ n := by simp
    rw [hprod_abs, smul_eq_mul]
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpos_coeff n), abs_pow,
      show (-|x|) ^ n = (-1 : ℝ) ^ n * |x| ^ n by rw [← mul_pow, neg_one_mul]]; ring
  have hprod_sum : Summable fun n ↦ ∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2 :=
    summable_sum_mul_antidiagonal_of_summable_norm' hf_norm hf_has.summable hg_norm hg_has.summable
  have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm
  rw [hf_has.tsum_eq, hg_has.tsum_eq] at htsum
  have hval : Real.exp (x / 2) * (1 - x) ^ (-1 / 2 : ℝ) = Real.sqrt (Real.exp x / (1 - x)) := by
    rw [Real.sqrt_div (Real.exp_pos x).le, Real.sqrt_eq_rpow (Real.exp x), ← Real.exp_mul,
      show x * (1 / 2 : ℝ) = x / 2 by ring, Real.sqrt_eq_rpow (1 - x),
      show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1x.le, ← div_eq_mul_inv]
  rw [hval] at htsum
  refine (htsum ▸ hprod_sum.hasSum).congr_fun fun n ↦ ?_
  have hq := congrArg (fun q : ℚ ↦ (q : ℝ) * x ^ n) (magicSquareCount_two_coeff_eq_conv n)
  have hrat_choose (m : ℕ) :
      Rat.cast (Ring.choose (-1 / 2 : ℚ) m) = Ring.choose (-1 / 2 : ℝ) m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hrecQ : ((m + 1 : ℕ) : ℚ) * Ring.choose (-1 / 2 : ℚ) (m + 1) =
          (-1 / 2 - (m : ℚ)) * Ring.choose (-1 / 2 : ℚ) m := by
        have h1 := Ring.descPochhammer_eq_factorial_smul_choose (-1 / 2 : ℚ) (m + 1)
        have h2 := Ring.descPochhammer_eq_factorial_smul_choose (-1 / 2 : ℚ) m
        have h3 : (descPochhammer ℤ (m + 1)).smeval (-1 / 2 : ℚ) =
            (descPochhammer ℤ m).smeval (-1 / 2 : ℚ) * (-1 / 2 - (m : ℚ)) := by
          rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
            Polynomial.smeval_X, Polynomial.smeval_natCast]; simp
        rw [h1, h2, Nat.factorial_succ, nsmul_eq_mul, nsmul_eq_mul] at h3
        push_cast at h3 ⊢
        have hm0 : ((m ! : ℕ) : ℚ) ≠ 0 := by positivity
        apply mul_left_cancel₀ hm0; linarith
      have hrecR : ((m + 1 : ℕ) : ℝ) * Ring.choose (-1 / 2 : ℝ) (m + 1) =
          (-1 / 2 - (m : ℝ)) * Ring.choose (-1 / 2 : ℝ) m := by
        have h1 := Ring.descPochhammer_eq_factorial_smul_choose (-1 / 2 : ℝ) (m + 1)
        have h2 := Ring.descPochhammer_eq_factorial_smul_choose (-1 / 2 : ℝ) m
        have h3 : (descPochhammer ℤ (m + 1)).smeval (-1 / 2 : ℝ) =
            (descPochhammer ℤ m).smeval (-1 / 2 : ℝ) * (-1 / 2 - (m : ℝ)) := by
          rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
            Polynomial.smeval_X, Polynomial.smeval_natCast]; simp
        rw [h1, h2, Nat.factorial_succ, nsmul_eq_mul, nsmul_eq_mul] at h3
        push_cast at h3 ⊢
        have hm0 : ((m ! : ℕ) : ℝ) ≠ 0 := by positivity
        apply mul_left_cancel₀ hm0; linarith
      have hcast := congrArg (Rat.cast : ℚ → ℝ) hrecQ
      push_cast at hcast hrecR ⊢
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      apply mul_left_cancel₀ hm1
      rw [hcast, ih, ← hrecR]
  push_cast at hq
  rw [Finset.sum_mul] at hq; rw [hq]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  dsimp only [f, g]; rw [hrat_choose p.2, ← Finset.mem_antidiagonal.mp hp, pow_add]; ring

end AnalyticRTwo

/-! ### 2. Poissonized Random Magical Squares (`r = 2`, Section 2 Proposition) -/

section Poissonized

private lemma measurable_sigmaMk_ms (n : ℕ) :
    Measurable (@Sigma.mk ℕ (fun m ↦ MagicSquare m 2) n) := fun _ _ ↦ trivial

private lemma measurable_sigma_of_ms {β : Type*} [MeasurableSpace β]
    (f : (Σ n : ℕ, MagicSquare n 2) → β) : Measurable f :=
  fun _ _ ↦ MeasurableSpace.measurableSet_iInf.mpr fun _ ↦ trivial

/-- Size PMF $\mathbb{P}_x(n) = (1 - x)^{1/2} e^{-x/2} H(n, 2) x^n / (n!)^2$ from the Section 2
Proposition. -/
noncomputable def poissonizedMagicSquareSizePMF (x : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (1 - x) * Real.exp (-x / 2) * (magicSquareCount n 2 : ℝ) * x ^ n / ((n ! : ℝ) ^ 2)

/-- Definitional unfolding of `poissonizedMagicSquareSizePMF`. -/
theorem poissonizedMagicSquareSizePMF_def (x : ℝ) (n : ℕ) :
    poissonizedMagicSquareSizePMF x n =
      Real.sqrt (1 - x) * Real.exp (-x / 2) * (magicSquareCount n 2 : ℝ) * x ^ n /
        ((n ! : ℝ) ^ 2) :=
  rfl

/-- Poissonized mixture measure on $\Sigma n : \mathbb{N},\, \mathcal{M}(n, 2)$ where
$N_x \sim \mathbb{P}_x$ and $\mathcal{A} \mid (N_x = n) \sim \mathrm{Uniform}(\mathcal{M}(n, 2))$.
-/
noncomputable def poissonizedMagicSquareMeasure (x : ℝ) : Measure (Σ n : ℕ, MagicSquare n 2) :=
  Measure.sum fun n ↦ ENNReal.ofReal (poissonizedMagicSquareSizePMF x n) •
    ((uniformMagicSquare n 2).map (@Sigma.mk ℕ (fun m ↦ MagicSquare m 2) n))

/-- Definitional unfolding of `poissonizedMagicSquareMeasure`. -/
theorem poissonizedMagicSquareMeasure_def (x : ℝ) :
    poissonizedMagicSquareMeasure x =
      Measure.sum fun n ↦ ENNReal.ofReal (poissonizedMagicSquareSizePMF x n) •
        ((uniformMagicSquare n 2).map (@Sigma.mk ℕ (fun m ↦ MagicSquare m 2) n)) :=
  rfl

private lemma poissonizedMagicSquareSizePMF_nonneg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    0 ≤ poissonizedMagicSquareSizePMF x n := by
  obtain ⟨hx0, _⟩ := Set.mem_Ioo.mp hx
  rw [poissonizedMagicSquareSizePMF_def]; positivity

private lemma poissonizedMagicSquareSizePMF_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    0 < poissonizedMagicSquareSizePMF x n := by
  obtain ⟨hx0, hx1⟩ := Set.mem_Ioo.mp hx
  rw [poissonizedMagicSquareSizePMF_def]
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hH : (0 : ℝ) < magicSquareCount n 2 := Nat.cast_pos.mpr (magicSquareCount_pos n 2)
  positivity

private lemma hasSum_poissonizedMagicSquareSizePMF {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (poissonizedMagicSquareSizePMF x) 1 := by
  obtain ⟨hx0, hx1⟩ := Set.mem_Ioo.mp hx
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hsum := (hasSum_magicSquareCount_two_div_sq_factorial (x := x)
    (Set.mem_Ioo.mpr ⟨by linarith, hx1⟩)).mul_left (Real.sqrt (1 - x) * Real.exp (-x / 2))
  have h1 : (Real.sqrt (1 - x) * Real.exp (-x / 2)) * Real.sqrt (Real.exp x / (1 - x)) = 1 := by
    rw [Real.sqrt_div (Real.exp_pos x).le, Real.sqrt_eq_rpow (Real.exp x), ← Real.exp_mul,
      show x * (1 / 2 : ℝ) = x / 2 by ring]
    have hsq : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr h1x).ne'
    calc Real.sqrt (1 - x) * Real.exp (-x / 2) * (Real.exp (x / 2) / Real.sqrt (1 - x))
      _ = (Real.sqrt (1 - x) / Real.sqrt (1 - x)) *
            (Real.exp (-x / 2) * Real.exp (x / 2)) := by ring
      _ = 1 := by
          rw [div_self hsq, ← Real.exp_add, show -x / 2 + x / 2 = 0 by ring,
            Real.exp_zero, mul_one]
  rw [h1] at hsum
  exact hsum.congr_fun fun n ↦ by rw [poissonizedMagicSquareSizePMF_def]; ring

/-- For $x \in (0, 1)$, `poissonizedMagicSquareMeasure x` is a probability measure. -/
theorem isProbabilityMeasure_poissonizedMagicSquareMeasure {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (poissonizedMagicSquareMeasure x) := by
  constructor; rw [poissonizedMagicSquareMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  have hterm (n : ℕ) :
      (ENNReal.ofReal (poissonizedMagicSquareSizePMF x n) •
        ((uniformMagicSquare n 2).map (@Sigma.mk ℕ (fun m ↦ MagicSquare m 2) n))) Set.univ =
        ENNReal.ofReal (poissonizedMagicSquareSizePMF x n) := by
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_sigmaMk_ms n) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
  rw [show (fun n ↦ (ENNReal.ofReal (poissonizedMagicSquareSizePMF x n) •
      ((uniformMagicSquare n 2).map (@Sigma.mk ℕ (fun m ↦ MagicSquare m 2) n))) Set.univ) =
      (fun n ↦ ENNReal.ofReal (poissonizedMagicSquareSizePMF x n)) from funext hterm]
  have hhas := hasSum_poissonizedMagicSquareSizePMF hx
  rw [← ENNReal.ofReal_tsum_of_nonneg (poissonizedMagicSquareSizePMF_nonneg hx) hhas.summable,
    hhas.tsum_eq, ENNReal.ofReal_one]

/-- Marginal distribution of `N_x` (`p.1`) under `poissonizedMagicSquareMeasure x`. -/
theorem poissonizedMagicSquareMeasure_real_fst {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (poissonizedMagicSquareMeasure x).real {p | p.1 = n} = poissonizedMagicSquareSizePMF x n := by
  have hm : MeasurableSet {p : Σ m : ℕ, MagicSquare m 2 | p.1 = n} :=
    measurable_sigma_of_ms Sigma.fst (measurableSet_singleton n)
  rw [Measure.real, poissonizedMagicSquareMeasure_def, Measure.sum_apply _ hm, tsum_eq_single n]
  · rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_sigmaMk_ms n) hm,
      show (@Sigma.mk ℕ (fun m ↦ MagicSquare m 2) n) ⁻¹' {p | p.1 = n} = Set.univ by ext A; simp,
      measure_univ, mul_one, ENNReal.toReal_ofReal (poissonizedMagicSquareSizePMF_nonneg hx n)]
  · intro m hm_ne
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_sigmaMk_ms m) hm,
      show (@Sigma.mk ℕ (fun k ↦ MagicSquare k 2) m) ⁻¹' {p | p.1 = n} = ∅ by ext A; simp [hm_ne],
      measure_empty, mul_zero]

/-- Conditional on `N_x = n`, `poissonizedMagicSquareMeasure x` equals `uniformMagicSquare n 2`
pushed forward along `Sigma.mk n`. -/
theorem poissonizedMagicSquareMeasure_cond_fst_eq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (poissonizedMagicSquareMeasure x)[|{p | p.1 = n}] =
      (uniformMagicSquare n 2).map (@Sigma.mk ℕ (fun m ↦ MagicSquare m 2) n) := by
  have hm : MeasurableSet {p : Σ m : ℕ, MagicSquare m 2 | p.1 = n} :=
    measurable_sigma_of_ms Sigma.fst (measurableSet_singleton n)
  ext s hs
  rw [ProbabilityTheory.cond_apply hm, poissonizedMagicSquareMeasure_def, Measure.sum_apply _ hm,
    Measure.sum_apply _ (hm.inter hs), tsum_eq_single n, tsum_eq_single n]
  · rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_sigmaMk_ms n) hm,
      show (@Sigma.mk ℕ (fun m ↦ MagicSquare m 2) n) ⁻¹' {p | p.1 = n} = Set.univ by ext A; simp,
      measure_univ, mul_one, smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_sigmaMk_ms n) (hm.inter hs),
      show (@Sigma.mk ℕ (fun m ↦ MagicSquare m 2) n) ⁻¹' ({p | p.1 = n} ∩ s) =
        (@Sigma.mk ℕ (fun m ↦ MagicSquare m 2) n) ⁻¹' s by ext A; simp,
      ← mul_assoc, ENNReal.inv_mul_cancel
        (ENNReal.ofReal_pos.mpr (poissonizedMagicSquareSizePMF_pos hx n)).ne' ENNReal.ofReal_ne_top,
      one_mul, Measure.map_apply (measurable_sigmaMk_ms n) hs]
  · intro m hm_ne
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_sigmaMk_ms m) (hm.inter hs),
      show (@Sigma.mk ℕ (fun k ↦ MagicSquare k 2) m) ⁻¹' ({p | p.1 = n} ∩ s) = ∅ by
        ext A; simp [hm_ne],
      measure_empty, mul_zero]
  · intro m hm_ne
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_sigmaMk_ms m) hm,
      show (@Sigma.mk ℕ (fun k ↦ MagicSquare k 2) m) ⁻¹' {p | p.1 = n} = ∅ by ext A; simp [hm_ne],
      measure_empty, mul_zero]

private noncomputable def msRateQ (i : ℕ) : ℚ :=
  if i = 1 then 1 else if 2 ≤ i then 1 / (2 * (i : ℚ)) else 0

private lemma msRateQ_eq_irred (i : ℕ) (hi : 1 ≤ i) :
    msRateQ i = (irreducibleCount i 2 : ℚ) / ((i ! : ℚ) ^ 2) := by
  rcases i with _ | _ | m
  · omega
  · simp [msRateQ]
  · have h2 : 2 ≤ m + 2 := by omega
    rw [msRateQ, ite_eq_right (by omega), ite_eq_left h2]
    have htwo : (2 : ℚ) * (irreducibleCount (m + 2) 2 : ℚ) =
        ((m + 2)! : ℚ) * ((m + 1)! : ℚ) := by exact_mod_cast two_mul_irreducibleCount_two h2
    have hfac : ((m + 2)! : ℚ) = ((m + 2 : ℕ) : ℚ) * ((m + 1)! : ℚ) := by
      exact_mod_cast Nat.factorial_succ (m + 1)
    have hne1 : ((m + 1)! : ℚ) ≠ 0 := by positivity
    have hne2 : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [hfac] at htwo ⊢; field_simp [hne1, hne2]; linarith

private noncomputable def msSingleExpCoeff (k : ℕ) (j : Fin k) (m : ℕ) : ℚ :=
  PowerSeries.coeff m ((PowerSeries.exp ℚ).subst
    (PowerSeries.C (msRateQ (j.1 + 1)) * PowerSeries.X ^ (j.1 + 1)))

private noncomputable def msExpPartialCoeff (k : ℕ) (s : Finset (Fin k)) (m : ℕ) : ℚ :=
  PowerSeries.coeff m ((PowerSeries.exp ℚ).subst
    (∑ j ∈ s, PowerSeries.C (msRateQ (j.1 + 1)) * PowerSeries.X ^ (j.1 + 1)))

private noncomputable def msZeroPrefixCoeff (k m : ℕ) : ℚ :=
  PowerSeries.coeff m (magicSquareCycleIndexSeries ℚ 2 (fun i ↦ if i ≤ k then 0 else 1))

private lemma constantCoeff_msTerm (k : ℕ) (j : Fin k) :
    PowerSeries.constantCoeff
      (PowerSeries.C (msRateQ (j.1 + 1)) * PowerSeries.X ^ (j.1 + 1)) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_C_mul_X_pow,
    ite_eq_right (Nat.succ_ne_zero j.1).symm]

private lemma msExpPartialCoeff_nonneg {k : ℕ} (s : Finset (Fin k)) (m : ℕ) :
    0 ≤ msExpPartialCoeff k s m := by
  dsimp only [msExpPartialCoeff]
  let g := ∑ j ∈ s, PowerSeries.C (msRateQ (j.1 + 1)) * PowerSeries.X ^ (j.1 + 1)
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_msTerm k j
  have hpow_nn (p : PowerSeries ℚ) (hp : ∀ n, 0 ≤ PowerSeries.coeff n p) (e : ℕ) :
      ∀ n, 0 ≤ PowerSeries.coeff n (p ^ e) := by
    induction e with
    | zero => intro n; cases n <;> simp [PowerSeries.coeff_one]
    | succ e ihe =>
      intro n; rw [pow_succ, PowerSeries.coeff_mul]
      exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (ihe q.1) (hp q.2)
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hg0)]
  refine finsum_nonneg fun d ↦ ?_
  rw [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
  refine mul_nonneg (by positivity) (hpow_nn g (fun n ↦ ?_) d m)
  rw [map_sum]; exact Finset.sum_nonneg fun j _ ↦ by
    rw [PowerSeries.coeff_C_mul_X_pow]
    split_ifs
    · dsimp only [msRateQ]; split_ifs <;> positivity
    · exact le_rfl

private lemma msSingleExpCoeff_mul_eq (k : ℕ) (j : Fin k) (x : ℝ) (m : ℕ) :
    (msSingleExpCoeff k j m : ℝ) * x ^ m =
      if j.1 + 1 ∣ m then
        ((msRateQ (j.1 + 1) : ℝ) * x ^ (j.1 + 1)) ^ (m / (j.1 + 1)) / ((m / (j.1 + 1))! : ℝ)
      else 0 := by
  dsimp only [msSingleExpCoeff]
  let tj : PowerSeries ℚ := PowerSeries.C (msRateQ (j.1 + 1)) * PowerSeries.X ^ (j.1 + 1)
  change (PowerSeries.coeff (R := ℚ) m ((PowerSeries.exp ℚ).subst tj) : ℝ) * x ^ m = _
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero'
    (constantCoeff_msTerm k j))]
  have hterm (d : ℕ) : PowerSeries.coeff d (PowerSeries.exp ℚ) • PowerSeries.coeff m (tj ^ d) =
      if m = (j.1 + 1) * d then (1 / (d ! : ℚ)) * (msRateQ (j.1 + 1)) ^ d else 0 := by
    dsimp only [tj]
    rw [mul_pow, ← map_pow, ← pow_mul, PowerSeries.coeff_C_mul_X_pow,
      PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [show (fun d ↦ PowerSeries.coeff d (PowerSeries.exp ℚ) • PowerSeries.coeff m (tj ^ d)) = _
    from funext hterm]
  split_ifs with hdvd
  · rw [finsum_eq_single _ (m / (j.1 + 1))]
    · rw [ite_eq_left (Nat.mul_div_cancel' hdvd).symm]; push_cast
      rw [show x ^ m = (x ^ (j.1 + 1)) ^ (m / (j.1 + 1)) by
        rw [← pow_mul, Nat.mul_div_cancel' hdvd], mul_pow]; ring
    · intro d hd; rw [ite_eq_right]; intro heq; apply hd
      rw [heq, Nat.mul_div_cancel_left d (Nat.succ_pos j.1)]
  · rw [finsum_eq_zero_of_forall_eq_zero fun d ↦ ite_eq_right fun heq ↦ hdvd ⟨d, heq⟩]; simp

private lemma summable_msExpPartialCoeff (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (s : Finset (Fin k)) :
    Summable (fun m : ℕ ↦ (msExpPartialCoeff k s m : ℝ) * x ^ m) ∧
      (∑' m : ℕ, (msExpPartialCoeff k s m : ℝ) * x ^ m) =
        ∏ j ∈ s, Real.exp ((msRateQ (j.1 + 1) : ℝ) * x ^ (j.1 + 1)) := by
  obtain ⟨hx0, _⟩ := Set.mem_Ioo.mp hx
  suffices h : HasSum (fun m : ℕ ↦ (msExpPartialCoeff k s m : ℝ) * x ^ m)
      (∏ j ∈ s, Real.exp ((msRateQ (j.1 + 1) : ℝ) * x ^ (j.1 + 1))) from ⟨h.summable, h.tsum_eq⟩
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun m ↦ ?_
    simp only [msExpPartialCoeff, Finset.sum_empty, PowerSeries.subst_zero_eq_C_constantCoeff,
      PowerSeries.constantCoeff_exp, map_one]
    cases m <;> simp
  | @insert j s hj ih =>
    have hfj_has : HasSum (fun m : ℕ ↦ (msSingleExpCoeff k j m : ℝ) * x ^ m)
        (Real.exp ((msRateQ (j.1 + 1) : ℝ) * x ^ (j.1 + 1))) := by
      have hexp := Real.exp_eq_exp_ℝ ▸
        NormedSpace.expSeries_div_hasSum_exp ((msRateQ (j.1 + 1) : ℝ) * x ^ (j.1 + 1))
      have hinj : Function.Injective (fun d : ℕ ↦ (j.1 + 1) * d) :=
        mul_right_injective₀ (Nat.succ_ne_zero j.1)
      rw [← hinj.hasSum_iff (f := fun m ↦ (msSingleExpCoeff k j m : ℝ) * x ^ m) (fun m hm ↦ by
          rw [msSingleExpCoeff_mul_eq, ite_eq_right]; rintro ⟨d, rfl⟩; exact hm ⟨d, rfl⟩)]
      exact hexp.congr_fun fun d ↦ by
        dsimp only [Function.comp_def]
        rw [msSingleExpCoeff_mul_eq, ite_eq_left (dvd_mul_right _ _),
          Nat.mul_div_cancel_left d (Nat.succ_pos j.1)]
    have hfj_nn (m : ℕ) : 0 ≤ (msSingleExpCoeff k j m : ℝ) * x ^ m := by
      rw [msSingleExpCoeff_mul_eq]; split_ifs <;> [skip; exact le_rfl]
      have hr_nn : (0 : ℝ) ≤ (msRateQ (j.1 + 1) : ℝ) := by
        dsimp only [msRateQ]; split_ifs <;> positivity
      positivity
    have ih_nn (m : ℕ) : 0 ≤ (msExpPartialCoeff k s m : ℝ) * x ^ m :=
      mul_nonneg (Rat.cast_nonneg.mpr (msExpPartialCoeff_nonneg s m)) (pow_nonneg hx0.le m)
    have hfn : Summable fun m ↦ ‖(msSingleExpCoeff k j m : ℝ) * x ^ m‖ :=
      hfj_has.summable.congr fun m ↦ (Real.norm_of_nonneg (hfj_nn m)).symm
    have hgn : Summable fun m ↦ ‖(msExpPartialCoeff k s m : ℝ) * x ^ m‖ :=
      ih.summable.congr fun m ↦ (Real.norm_of_nonneg (ih_nn m)).symm
    have hprod_sum :=
      summable_sum_mul_antidiagonal_of_summable_norm' hfn hfj_has.summable hgn ih.summable
    have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hgn
    rw [hfj_has.tsum_eq, ih.tsum_eq] at htsum
    rw [Finset.prod_insert hj]
    refine (htsum ▸ hprod_sum.hasSum).congr_fun fun m ↦ ?_
    have hins : msExpPartialCoeff k (insert j s) m =
        ∑ p ∈ Finset.antidiagonal m, msSingleExpCoeff k j p.1 * msExpPartialCoeff k s p.2 := by
      dsimp only [msExpPartialCoeff, msSingleExpCoeff]
      let term (i : Fin k) : PowerSeries ℚ :=
        PowerSeries.C (msRateQ (i.1 + 1)) * PowerSeries.X ^ (i.1 + 1)
      have hs0 : PowerSeries.constantCoeff (∑ i ∈ s, term i) = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_msTerm k i
      change PowerSeries.coeff m ((PowerSeries.exp ℚ).subst (∑ i ∈ insert j s, term i)) = _
      rw [Finset.sum_insert hj, exp_subst_add_zero (constantCoeff_msTerm k j) hs0,
        PowerSeries.coeff_mul]
    rw [hins, Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Rat.cast_mul, ← Finset.mem_antidiagonal.mp hp, pow_add]; ring

private lemma tsum_msZeroPrefixCoeff (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun m : ℕ ↦ (msZeroPrefixCoeff k m : ℝ) * x ^ m) ∧
      (∑' m : ℕ, (msZeroPrefixCoeff k m : ℝ) * x ^ m) =
        Real.sqrt (Real.exp x / (1 - x)) *
          ∏ j : Fin k, Real.exp (-((msRateQ (j.1 + 1) : ℝ) * x ^ (j.1 + 1))) := by
  obtain ⟨hx0, hx1⟩ := Set.mem_Ioo.mp hx
  let a (m : ℕ) : ℝ := (msZeroPrefixCoeff k m : ℝ) * x ^ m
  have ha_nn (m : ℕ) : 0 ≤ a m := by
    dsimp only [a, msZeroPrefixCoeff]; rw [coeff_magicSquareCycleIndexSeries]
    have hge : 0 ≤ (1 / ((m ! : ℚ) ^ 2)) * ∑ A : MagicSquare m 2,
        ∏ i ∈ Finset.Icc 1 m, (if i ≤ k then (0 : ℚ) else 1) ^ componentCount A i :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by
        split_ifs <;> positivity)
    exact mul_nonneg (Rat.cast_nonneg.mpr hge) (pow_nonneg hx0.le m)
  have ha_le (m : ℕ) : a m ≤ ((magicSquareCount m 2 : ℝ) / ((m ! : ℝ) ^ 2)) * x ^ m := by
    dsimp only [a, msZeroPrefixCoeff]; rw [coeff_magicSquareCycleIndexSeries]
    have htle (A : MagicSquare m 2) :
        ∏ i ∈ Finset.Icc 1 m, (if i ≤ k then (0 : ℚ) else 1) ^ componentCount A i ≤ 1 := by
      by_cases h0 : ∃ i ∈ Finset.Icc 1 m, i ≤ k ∧ componentCount A i ≠ 0
      · obtain ⟨i, hi, hik, hne⟩ := h0
        rw [Finset.prod_eq_zero hi (by rw [ite_eq_left hik, zero_pow hne])]; norm_num
      · push Not at h0
        rw [Finset.prod_eq_one fun i hi ↦ by
          by_cases hik : i ≤ k
          · rw [h0 i hi hik, pow_zero]
          · rw [ite_eq_right hik, one_pow]]
    have hle1 : (1 / ((m ! : ℚ) ^ 2)) * ∑ A : MagicSquare m 2,
        ∏ i ∈ Finset.Icc 1 m, (if i ≤ k then (0 : ℚ) else 1) ^ componentCount A i ≤
        (magicSquareCount m 2 : ℚ) / ((m ! : ℚ) ^ 2) := by
      calc (1 / ((m ! : ℚ) ^ 2)) * ∑ A : MagicSquare m 2, _
        _ ≤ (1 / ((m ! : ℚ) ^ 2)) * ∑ _A : MagicSquare m 2, (1 : ℚ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A _ ↦ htle A) (by positivity)
        _ = (magicSquareCount m 2 : ℚ) / ((m ! : ℚ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, ← magicSquareCount_def, nsmul_eq_mul, mul_one,
              one_div_mul_eq_div]
    have hle1_r : (1 / ((m ! : ℝ) ^ 2)) * ∑ A : MagicSquare m 2,
        ∏ i ∈ Finset.Icc 1 m, (if i ≤ k then (0 : ℝ) else 1) ^ componentCount A i ≤
        (magicSquareCount m 2 : ℝ) / ((m ! : ℝ) ^ 2) := by
      calc (1 / ((m ! : ℝ) ^ 2)) * ∑ A : MagicSquare m 2,
            ∏ i ∈ Finset.Icc 1 m, (if i ≤ k then (0 : ℝ) else 1) ^ componentCount A i
        _ ≤ (1 / ((m ! : ℝ) ^ 2)) * ∑ _A : MagicSquare m 2, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A _ ↦ by
              have hc := Rat.cast_le (K := ℝ).mpr (htle A)
              simpa only [Rat.cast_prod, Rat.cast_pow, Rat.cast_one, apply_ite (Rat.cast : ℚ → ℝ),
                Rat.cast_zero] using hc) (by positivity)
        _ = (magicSquareCount m 2 : ℝ) / ((m ! : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, ← magicSquareCount_def, nsmul_eq_mul, mul_one,
              one_div_mul_eq_div]
    have hcast_eq : (Rat.cast ((algebraMap ℚ ℚ) (1 / ((m ! : ℚ) ^ 2)) * ∑ A : MagicSquare m 2,
          ∏ i ∈ Finset.Icc 1 m, (if i ≤ k then (0 : ℚ) else 1) ^ componentCount A i) : ℝ) =
        (1 / ((m ! : ℝ) ^ 2)) * ∑ A : MagicSquare m 2,
          ∏ i ∈ Finset.Icc 1 m, (if i ≤ k then (0 : ℝ) else 1) ^ componentCount A i := by
      simp only [Algebra.algebraMap_self, RingHom.id_apply, Rat.cast_mul, Rat.cast_div,
        Rat.cast_one, Rat.cast_pow, Rat.cast_natCast, Rat.cast_sum, Rat.cast_prod]
      refine congrArg _ (Finset.sum_congr rfl fun A _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_)
      split_ifs <;> simp
    rw [hcast_eq]
    exact mul_le_mul_of_nonneg_right hle1_r (pow_nonneg hx0.le m)
  have htot :=
    hasSum_magicSquareCount_two_div_sq_factorial (x := x) (Set.mem_Ioo.mpr ⟨by linarith, hx1⟩)
  have ha_sum : Summable a := Summable.of_nonneg_of_le ha_nn ha_le htot.summable
  obtain ⟨hb_sum, hb_tsum⟩ := summable_msExpPartialCoeff k hx Finset.univ
  let b (m : ℕ) : ℝ := (msExpPartialCoeff k Finset.univ m : ℝ) * x ^ m
  have hP_mul : magicSquareCycleIndexSeries ℚ 2 (fun i ↦ if i ≤ k then 0 else 1) *
        (PowerSeries.exp ℚ).subst (∑ j : Fin k,
          PowerSeries.C (msRateQ (j.1 + 1)) * PowerSeries.X ^ (j.1 + 1)) =
      PowerSeries.mk (fun m ↦ (magicSquareCount m 2 : ℚ) / ((m ! : ℚ) ^ 2)) := by
    let term (j : Fin k) : PowerSeries ℚ :=
      PowerSeries.C (msRateQ (j.1 + 1)) * PowerSeries.X ^ (j.1 + 1)
    let gP : PowerSeries ℚ := PowerSeries.mk fun n ↦
      if 1 ≤ n then ((irreducibleCount n 2 : ℚ) / ((n ! : ℚ) ^ 2)) * (if n ≤ k then 0 else 1) else 0
    have hgP0 : PowerSeries.constantCoeff gP = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp
    have hg10 : PowerSeries.constantCoeff (∑ j : Fin k, term j) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_msTerm k j
    have hg_sum : gP + ∑ j : Fin k, term j =
        PowerSeries.mk fun n ↦
          if 1 ≤ n then (irreducibleCount n 2 : ℚ) / ((n ! : ℚ) ^ 2) else 0 := by
      ext m; rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, map_sum]
      simp_rw [term, PowerSeries.coeff_C_mul_X_pow]
      by_cases hm1 : 1 ≤ m
      · by_cases hmk : m ≤ k
        · rw [ite_eq_left hm1, ite_eq_left hm1, ite_eq_left hmk, mul_zero, zero_add,
            Finset.sum_eq_single ⟨m - 1, by omega⟩]
          · rw [ite_eq_left (by dsimp; omega), show m - 1 + 1 = m by omega, msRateQ_eq_irred m hm1]
          · intro j _ hj; rw [ite_eq_right]; intro hmj; apply hj; ext; dsimp; omega
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_left hm1, ite_eq_left hm1, ite_eq_right hmk, mul_one,
            Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega), add_zero]
      · have hm0 : m = 0 := by omega
        subst hm0; simp
    have hP_eq : magicSquareCycleIndexSeries ℚ 2 (fun i ↦ if i ≤ k then 0 else 1) =
        (PowerSeries.exp ℚ).subst gP := by
      simpa only [gP, Algebra.algebraMap_self, RingHom.id_apply] using
        magicSquareCycleIndexSeries_eq_exp_subst ℚ (by decide : 1 ≤ 2)
          (fun i ↦ if i ≤ k then 0 else 1)
    have hconst := (magicSquareCycleIndexSeries_const_one ℚ (by decide : 1 ≤ 2)).symm
    change magicSquareCycleIndexSeries ℚ 2 (fun i ↦ if i ≤ k then 0 else 1) *
      (PowerSeries.exp ℚ).subst (∑ j : Fin k, term j) = _
    rw [hP_eq, ← exp_subst_add_zero hgP0 hg10, hg_sum]
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using hconst
  have ha_norm : Summable fun m ↦ ‖a m‖ :=
    ha_sum.congr fun m ↦ (Real.norm_of_nonneg (ha_nn m)).symm
  have hb_norm : Summable fun m ↦ ‖b m‖ :=
    hb_sum.congr fun m ↦ (Real.norm_of_nonneg (mul_nonneg
      (Rat.cast_nonneg.mpr (msExpPartialCoeff_nonneg Finset.univ m)) (pow_nonneg hx0.le m))).symm
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_norm hb_norm
  have hanti (m : ℕ) : ∑ p ∈ Finset.antidiagonal m, a p.1 * b p.2 =
      ((magicSquareCount m 2 : ℝ) / ((m ! : ℝ) ^ 2)) * x ^ m := by
    have hcoeff : ∑ p ∈ Finset.antidiagonal m,
          msZeroPrefixCoeff k p.1 * msExpPartialCoeff k Finset.univ p.2 =
        (magicSquareCount m 2 : ℚ) / ((m ! : ℚ) ^ 2) := by
      dsimp only [msZeroPrefixCoeff, msExpPartialCoeff]
      rw [← PowerSeries.coeff_mul, hP_mul, PowerSeries.coeff_mk]
    have hcast := congrArg (fun q : ℚ ↦ (q : ℝ) * x ^ m) hcoeff
    push_cast at hcast; rw [Finset.sum_mul] at hcast; rw [← hcast]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    dsimp only [a, b]; rw [← Finset.mem_antidiagonal.mp hp, pow_add]; ring
  rw [show (fun m ↦ ∑ p ∈ Finset.antidiagonal m, a p.1 * b p.2) = _ from funext hanti,
    htot.tsum_eq, hb_tsum] at hcauchy
  have hpos_prod : 0 < ∏ j : Fin k, Real.exp ((msRateQ (j.1 + 1) : ℝ) * x ^ (j.1 + 1)) :=
    Finset.prod_pos fun _ _ ↦ Real.exp_pos _
  refine ⟨ha_sum, ?_⟩
  rw [(eq_div_iff hpos_prod.ne').mpr hcauchy, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [← Real.exp_neg]

private lemma msRateR_eq (x : ℝ) (i : ℕ) (hi : 1 ≤ i) :
    (msRateQ i : ℝ) * x ^ i = if i = 1 then x else x ^ i / (2 * (i : ℝ)) := by
  rcases i with _ | _ | m
  · omega
  · simp [msRateQ]
  · simp only [msRateQ, show m + 2 ≠ 1 by omega, ↓reduceIte, show 2 ≤ m + 2 by omega]
    push_cast; ring

private lemma poissonizedMagicSquareMeasure_real_forall_eq
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) (q : Fin k → ℕ) :
    (poissonizedMagicSquareMeasure x).real {p | ∀ j : Fin k, componentCount p.2 (j.1 + 1) = q j} =
      ∏ j : Fin k, (poissonMeasure (Real.toNNReal
        (if j.1 + 1 = 1 then x else x ^ (j.1 + 1) / (2 * ((j.1 + 1 : ℕ) : ℝ))))).real {q j} := by
  obtain ⟨hx0, hx1⟩ := Set.mem_Ioo.mp hx
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  let E : Set (Σ n : ℕ, MagicSquare n 2) := {p | ∀ j : Fin k, componentCount p.2 (j.1 + 1) = q j}
  have hE : MeasurableSet E := by
    rw [show E = ⋂ j : Fin k, {p | componentCount p.2 (j.1 + 1) = q j} by ext p; simp [E]]
    exact MeasurableSet.iInter fun j ↦
      (measurable_sigma_of_ms (fun p ↦ componentCount p.2 (j.1 + 1))) (measurableSet_singleton _)
  let M : ℕ := ∑ j : Fin k, (j.1 + 1) * q j
  let Rq : ℝ := ∏ j : Fin k, (msRateQ (j.1 + 1) : ℝ) ^ q j / ((q j)! : ℝ)
  let c₀ : ℝ := Real.sqrt (1 - x) * Real.exp (-x / 2)
  have hterm (n : ℕ) :
      ((ENNReal.ofReal (poissonizedMagicSquareSizePMF x n) •
        ((uniformMagicSquare n 2).map (@Sigma.mk ℕ (fun m ↦ MagicSquare m 2) n))) E).toReal =
        if M ≤ n then c₀ * x ^ M * Rq * ((msZeroPrefixCoeff k (n - M) : ℝ) * x ^ (n - M))
        else 0 := by
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_sigmaMk_ms n) hE,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (poissonizedMagicSquareSizePMF_nonneg hx n)]
    change _ * (uniformMagicSquare n 2).real ((@Sigma.mk ℕ (fun m ↦ MagicSquare m 2) n) ⁻¹' E) = _
    rw [show (@Sigma.mk ℕ (fun m ↦ MagicSquare m 2) n) ⁻¹' E =
        {A | ∀ j : Fin k, componentCount A (j.1 + 1) = q j} from rfl,
      uniformMagicSquare_real_forall_componentCount_eq (by decide : 1 ≤ 2) n k q]
    split_ifs with hle
    · rw [poissonizedMagicSquareSizePMF_def,
        show x ^ n = x ^ M * x ^ (n - M) by rw [← pow_add, Nat.add_sub_of_le hle]]
      have hH : (magicSquareCount n 2 : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (magicSquareCount_pos n 2).ne'
      have hfac : ((n ! : ℝ) ^ 2) ≠ 0 := by positivity
      have hRq : ∏ j : Fin k, ((irreducibleCount (j.1 + 1) 2 : ℝ) / (((j.1 + 1)! : ℝ) ^ 2)) ^ q j /
          ((q j)! : ℝ) = Rq := Finset.prod_congr rfl fun j _ ↦ by
        have hq := congrArg (Rat.cast : ℚ → ℝ) (msRateQ_eq_irred (j.1 + 1) (Nat.succ_pos j.1))
        push_cast at hq; rw [← hq]
      rw [hRq]; dsimp only [c₀, msZeroPrefixCoeff, M]; field_simp [hH, hfac]
    · rw [mul_zero]
  obtain ⟨hP_sum, hP_tsum⟩ := tsum_msZeroPrefixCoeff k hx
  have hsum_all : HasSum (fun n : ℕ ↦ ((ENNReal.ofReal (poissonizedMagicSquareSizePMF x n) •
        ((uniformMagicSquare n 2).map (@Sigma.mk ℕ (fun m ↦ MagicSquare m 2) n))) E).toReal)
      (∏ j : Fin k, (poissonMeasure (Real.toNNReal
        (if j.1 + 1 = 1 then x else x ^ (j.1 + 1) / (2 * ((j.1 + 1 : ℕ) : ℝ))))).real {q j}) := by
    rw [show (fun n ↦ _) = _ from funext hterm, ← hasSum_nat_add_iff' M,
      Finset.sum_eq_zero (fun n hn ↦ ite_eq_right (not_le.mpr (Finset.mem_range.mp hn))), sub_zero]
    rw [show (fun n : ℕ ↦ if M ≤ n + M then
          c₀ * x ^ M * Rq * ((msZeroPrefixCoeff k (n + M - M) : ℝ) * x ^ (n + M - M)) else 0) =
        fun n ↦ (c₀ * x ^ M * Rq) * ((msZeroPrefixCoeff k n : ℝ) * x ^ n) by
      ext n; rw [ite_eq_left (Nat.le_add_left M n), Nat.add_sub_cancel]]
    have hprod_eq : (c₀ * x ^ M * Rq) * (Real.sqrt (Real.exp x / (1 - x)) *
          ∏ j : Fin k, Real.exp (-((msRateQ (j.1 + 1) : ℝ) * x ^ (j.1 + 1)))) =
        ∏ j : Fin k, (poissonMeasure (Real.toNNReal
          (if j.1 + 1 = 1 then x else x ^ (j.1 + 1) / (2 * ((j.1 + 1 : ℕ) : ℝ))))).real {q j} := by
      have hc1 : c₀ * Real.sqrt (Real.exp x / (1 - x)) = 1 := by
        dsimp only [c₀]; rw [Real.sqrt_div (Real.exp_pos x).le, Real.sqrt_eq_rpow (Real.exp x),
          ← Real.exp_mul, show x * (1 / 2 : ℝ) = x / 2 by ring]
        have hsq : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr h1x).ne'
        calc Real.sqrt (1 - x) * Real.exp (-x / 2) * (Real.exp (x / 2) / Real.sqrt (1 - x))
          _ = (Real.sqrt (1 - x) / Real.sqrt (1 - x)) *
                (Real.exp (-x / 2) * Real.exp (x / 2)) := by ring
          _ = 1 := by
              rw [div_self hsq, ← Real.exp_add, show -x / 2 + x / 2 = 0 by ring,
                Real.exp_zero, mul_one]
      have hxM : x ^ M = ∏ j : Fin k, (x ^ (j.1 + 1)) ^ q j := by
        dsimp only [M]
        induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
            simp only [Finset.sum_insert hj, Finset.prod_insert hj, pow_add, pow_mul, ih]
      calc (c₀ * x ^ M * Rq) * (Real.sqrt (Real.exp x / (1 - x)) *
            ∏ j : Fin k, Real.exp (-((msRateQ (j.1 + 1) : ℝ) * x ^ (j.1 + 1))))
        _ = (c₀ * Real.sqrt (Real.exp x / (1 - x))) *
            (x ^ M * Rq * ∏ j : Fin k, Real.exp (-((msRateQ (j.1 + 1) : ℝ) * x ^ (j.1 + 1)))) := by
            ring
        _ = ∏ j : Fin k, (((msRateQ (j.1 + 1) : ℝ) * x ^ (j.1 + 1)) ^ q j / ((q j)! : ℝ) *
              Real.exp (-((msRateQ (j.1 + 1) : ℝ) * x ^ (j.1 + 1)))) := by
            rw [hc1, one_mul, hxM]; dsimp only [Rq]
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun j _ ↦ by rw [mul_pow]; ring
        _ = _ := Finset.prod_congr rfl fun j _ ↦ by
            rw [poissonMeasure_real_singleton, msRateR_eq x (j.1 + 1) (Nat.succ_pos j.1),
              Real.coe_toNNReal _ (by split_ifs <;> positivity)]; ring
    rw [← hprod_eq, ← hP_tsum]; exact hP_sum.hasSum.mul_left (c₀ * x ^ M * Rq)
  have hfin (n : ℕ) :
      ((ENNReal.ofReal (poissonizedMagicSquareSizePMF x n) •
        ((uniformMagicSquare n 2).map (@Sigma.mk ℕ (fun m ↦ MagicSquare m 2) n))) E) ≠ ∞ := by
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_sigmaMk_ms n) hE]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [Measure.real, poissonizedMagicSquareMeasure_def, Measure.sum_apply _ hE,
    ENNReal.tsum_toReal_eq hfin, hsum_all.tsum_eq]

/-- **Section 2 Proposition (joint product law, repaired to `r = 2`)**: under
`poissonizedMagicSquareMeasure x` ($x \in (0, 1)$), the component-count process
$(\chi_1(\mathcal{A}), \chi_2(\mathcal{A}), \ldots)$ has the infinite product law of independent
$\mathrm{Poisson}(\lambda_i)$ distributions with $\lambda_1 = x$ and $\lambda_i = x^i / (2i)$ for
$i \ge 2$. -/
theorem hasLaw_pi_componentCount_poissonizedMagicSquareMeasure {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasLaw (fun (p : Σ n : ℕ, MagicSquare n 2) (i : ℕ+) ↦ componentCount p.2 i)
      (Measure.infinitePi fun i : ℕ+ ↦
        poissonMeasure (Real.toNNReal (if (i : ℕ) = 1 then x else x ^ (i : ℕ) / (2 * (i : ℝ)))))
      (poissonizedMagicSquareMeasure x) := by
  let lam : ℕ+ → ℝ≥0 := fun i ↦
    Real.toNNReal (if (i : ℕ) = 1 then x else x ^ (i : ℕ) / (2 * (i : ℝ)))
  let X : (Σ n : ℕ, MagicSquare n 2) → ℕ+ → ℕ := fun p i ↦ componentCount p.2 i
  have hX_meas : Measurable X := measurable_sigma_of_ms X
  refine ⟨hX_meas.aemeasurable, Measure.eq_infinitePi _ fun s t _ ↦ ?_⟩
  classical
  let k : ℕ := s.sup (fun i : ℕ+ ↦ i.1)
  let T : Fin k → Set ℕ := fun j ↦ if Nat.succPNat j.1 ∈ s then t (Nat.succPNat j.1) else Set.univ
  let μk : Measure (Fin k → ℕ) := Measure.pi fun j : Fin k ↦ poissonMeasure (lam (Nat.succPNat j.1))
  let Xk : (Σ n : ℕ, MagicSquare n 2) → Fin k → ℕ := fun p j ↦ componentCount p.2 (j.1 + 1)
  have hXk_meas : Measurable Xk := measurable_sigma_of_ms Xk
  have hpre : X ⁻¹' (Set.pi (s : Set ℕ+) t) = Xk ⁻¹' (Set.univ.pi T) := by
    ext p; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_univ, forall_const,
      X, Xk, T]
    refine ⟨fun hp j ↦ by split_ifs with hj <;> [exact hp _ hj; trivial], fun hp i hi ↦ ?_⟩
    have hik : i.1 ≤ k := Finset.le_sup (f := fun z : ℕ+ ↦ z.1) hi
    have hp' := hp ⟨i.1 - 1, by have := i.2; omega⟩
    have hi_eq : Nat.succPNat (⟨i.1 - 1, by have := i.2; omega⟩ : Fin k).1 = i :=
      PNat.eq (by change (i.1 - 1) + 1 = i.1; have := i.2; omega)
    rw [hi_eq, ite_eq_left hi] at hp'
    rwa [show (⟨i.1 - 1, by have := i.2; omega⟩ : Fin k).1 + 1 = (i : ℕ)
      from Nat.sub_add_cancel i.2] at hp'
  have hprod_eq : (∏ i ∈ s, poissonMeasure (lam i) (t i)) = μk (Set.univ.pi T) := by
    rw [Measure.pi_pi]; symm
    have hprod_not : ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ Nat.succPNat j.1 ∈ s),
        poissonMeasure (lam (Nat.succPNat j.1)) (T j) = 1 :=
      Finset.prod_eq_one fun j hj ↦ by
        dsimp only [T]; rw [ite_eq_right (Finset.mem_filter.mp hj).2, measure_univ]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun j : Fin k ↦ Nat.succPNat j.1 ∈ s),
      hprod_not, mul_one]
    refine Finset.prod_bij (fun j _ ↦ Nat.succPNat j.1) (fun j hj ↦ (Finset.mem_filter.mp hj).2)
      (fun j₁ _ j₂ _ h ↦ Fin.ext
        (by have := congrArg PNat.val h; change j₁.1 + 1 = j₂.1 + 1 at this; omega))
      (fun i hi ↦ ⟨⟨i.1 - 1,
          by have := Finset.le_sup (f := fun z : ℕ+ ↦ z.1) hi; have := i.2; omega⟩,
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by convert hi using 1; exact PNat.eq (Nat.sub_add_cancel i.2)⟩,
        PNat.eq (Nat.sub_add_cancel i.2)⟩)
      (fun j hj ↦ by dsimp only [T]; rw [ite_eq_left (Finset.mem_filter.mp hj).2])
  have hmap_eq : (poissonizedMagicSquareMeasure x).map Xk = μk := by
    refine Measure.ext_of_singleton fun q ↦ ?_
    rw [Measure.map_apply hXk_meas (measurableSet_singleton q),
      show Xk ⁻¹' {q} = {p | ∀ j : Fin k, componentCount p.2 (j.1 + 1) = q j}
        by ext p; simp [Xk, funext_iff],
      show ({q} : Set (Fin k → ℕ)) = Set.univ.pi fun j ↦ {q j} by ext y; simp [funext_iff],
      Measure.pi_pi]
    have h_eq : (poissonizedMagicSquareMeasure x).real
          {p | ∀ j : Fin k, componentCount p.2 (j.1 + 1) = q j} =
        (∏ j : Fin k, poissonMeasure (lam (Nat.succPNat j.1)) {q j}).toReal := by
      rw [ENNReal.toReal_prod]; exact poissonizedMagicSquareMeasure_real_forall_eq hx k q
    rw [Measure.real] at h_eq
    have : IsProbabilityMeasure (poissonizedMagicSquareMeasure x) :=
      isProbabilityMeasure_poissonizedMagicSquareMeasure hx
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.prod_ne_top fun _ _ ↦ measure_ne_top _ _)).mp h_eq
  rw [Measure.map_apply hX_meas
      (MeasurableSet.pi s.countable_toSet (fun _ _ ↦ MeasurableSet.of_discrete)),
    hpre, hprod_eq, ← Measure.map_apply hXk_meas
      (MeasurableSet.univ_pi (fun _ ↦ MeasurableSet.of_discrete)), hmap_eq]

/-- **Section 2 Proposition (marginal laws)**: under `poissonizedMagicSquareMeasure x`,
$\chi_1(\mathcal{A}) \sim \mathrm{Poisson}(x)$ and
$\chi_i(\mathcal{A}) \sim \mathrm{Poisson}(x^i / (2i))$ for $i \ge 2$. -/
theorem hasLaw_componentCount_poissonizedMagicSquareMeasure {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (i : ℕ+) :
    HasLaw (fun p : Σ n : ℕ, MagicSquare n 2 ↦ componentCount p.2 i)
      (poissonMeasure
        (Real.toNNReal (if (i : ℕ) = 1 then x else x ^ (i : ℕ) / (2 * (i : ℝ)))))
      (poissonizedMagicSquareMeasure x) := by
  have hlaw := hasLaw_pi_componentCount_poissonizedMagicSquareMeasure hx
  refine ⟨(measurable_pi_apply i).comp_aemeasurable hlaw.aemeasurable, ?_⟩
  rw [show (fun p : Σ n : ℕ, MagicSquare n 2 ↦ componentCount p.2 i) =
      (fun f : ℕ+ → ℕ ↦ f i) ∘ (fun p j ↦ componentCount p.2 j) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hlaw.aemeasurable,
    hlaw.map_eq, Measure.infinitePi_map_eval]

/-- **Section 2 Proposition (independence)**: under `poissonizedMagicSquareMeasure x`, the
component counts $\{\chi_i(\mathcal{A}) : i \ge 1\}$ are mutually independent. -/
theorem iIndepFun_componentCount_poissonizedMagicSquareMeasure {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iIndepFun (fun (i : ℕ+) (p : Σ n : ℕ, MagicSquare n 2) ↦ componentCount p.2 i)
      (poissonizedMagicSquareMeasure x) := by
  have : IsProbabilityMeasure (poissonizedMagicSquareMeasure x) :=
    isProbabilityMeasure_poissonizedMagicSquareMeasure hx
  exact (iIndepFun_iff_hasLaw_Pi_infinitePi
    (fun i ↦ hasLaw_componentCount_poissonizedMagicSquareMeasure hx i)
    (measurable_sigma_of_ms _).aemeasurable).mpr
    (hasLaw_pi_componentCount_poissonizedMagicSquareMeasure hx)

end Poissonized

/-! ### 3. General Conditional-Poisson Law (L206) and Logarithmic Condition for `r = 2` (L207) -/

section ConditionalPoisson

/-- **Conditional-Poisson identity (`main.tex` L206)**: for every `1 ≤ r` and `0 < x`, if
$Z_i \sim \mathrm{Poisson}(f(i, r) x^i / (i!)^2)$ are independent, then
$\mathbb{P}(\sum_{i=1}^n i Z_i = n) > 0$ and the conditional law of $(Z_1, \ldots, Z_n)$ given
$\sum_{i=1}^n i Z_i = n$ equals that of $(\chi_1(\mathcal{A}_n), \ldots, \chi_n(\mathcal{A}_n))$
under `uniformMagicSquare n r`. -/
theorem cond_infinitePi_poissonMeasure_eq_uniformMagicSquare {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : 0 < x) (n : ℕ) :
    let lam : ℕ+ → ℝ≥0 := fun i ↦
      Real.toNNReal ((irreducibleCount i r : ℝ) * x ^ (i : ℕ) / (((i : ℕ)! : ℝ) ^ 2))
    let P' : Measure (ℕ+ → ℕ) := Measure.infinitePi fun i : ℕ+ ↦ poissonMeasure (lam i)
    let S : Set (ℕ+ → ℕ) :=
      {ω | ∑ j : Fin n, (j.1 + 1) * ω ⟨j.1 + 1, Nat.succ_pos j.1⟩ = n}
    0 < P' S ∧
      ((P'[|S]).map fun ω (j : Fin n) ↦ ω ⟨j.1 + 1, Nat.succ_pos j.1⟩) =
        (uniformMagicSquare n r).map fun A (j : Fin n) ↦ componentCount A (j.1 + 1) := by
  intro lam P' S
  let proj (ω : ℕ+ → ℕ) (j : Fin n) : ℕ := ω ⟨j.1 + 1, Nat.succ_pos j.1⟩
  have hproj_meas : Measurable proj := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hS_meas : MeasurableSet S :=
    hproj_meas (t := {q : Fin n → ℕ | ∑ j : Fin n, (j.1 + 1) * q j = n}) MeasurableSet.of_discrete
  have hmap_proj (q : Fin n → ℕ) :
      P' (proj ⁻¹' {q}) = ∏ j : Fin n, poissonMeasure (lam ⟨j.1 + 1, Nat.succ_pos j.1⟩) {q j} := by
    let s : Finset ℕ+ := Finset.univ.image fun j : Fin n ↦ ⟨j.1 + 1, Nat.succ_pos j.1⟩
    let t : ℕ+ → Set ℕ := fun i ↦
      if h : 1 ≤ i.1 ∧ i.1 ≤ n then {q ⟨i.1 - 1, by omega⟩} else Set.univ
    have hpre : proj ⁻¹' {q} = Set.pi (s : Set ℕ+) t := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_pi,
        Finset.mem_coe, proj, s, t]
      refine ⟨fun h i hi ↦ ?_, fun h j ↦ ?_⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
        have hle_j : 1 ≤ (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+).1 ∧
            (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+).1 ≤ n := ⟨Nat.succ_pos j.1, j.2⟩
        rw [dite_eq_left hle_j]; simpa using h j
      · have hj := h ⟨j.1 + 1, Nat.succ_pos j.1⟩ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        have hle_j : 1 ≤ (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+).1 ∧
            (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+).1 ≤ n := ⟨Nat.succ_pos j.1, j.2⟩
        rw [dite_eq_left hle_j] at hj; simpa using hj
    rw [hpre, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]; symm
    refine Finset.prod_bij (fun (j : Fin n) _ ↦ (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+))
      (fun j _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j))
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg PNat.val h; dsimp at this; omega))
      (fun i hi ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact ⟨j, Finset.mem_univ j, rfl⟩)
      (fun j _ ↦ by
        have hle_j : 1 ≤ (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+).1 ∧
            (⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℕ+).1 ≤ n := ⟨Nat.succ_pos j.1, j.2⟩
        simp only [t, dite_eq_left hle_j]; rfl)
  let cExp : ℝ≥0∞ :=
    (∏ j : Fin n, ENNReal.ofReal (Real.exp (-(lam ⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℝ)))) *
      ENNReal.ofReal (x ^ n * ((n ! : ℝ) ^ 2)⁻¹)
  have hterm_q (q : Fin n → ℕ) (hq : ∑ j : Fin n, (j.1 + 1) * q j = n) :
      P' (proj ⁻¹' {q}) = cExp * ENNReal.ofReal
          (magicSquareCountWithSpectrum n r
            (fun i ↦ if h : 1 ≤ i ∧ i ≤ n then q ⟨i - 1, by omega⟩ else 0) : ℝ) := by
    rw [hmap_proj q]
    let a : ℕ → ℕ := fun i ↦ if h : 1 ≤ i ∧ i ≤ n then q ⟨i - 1, by omega⟩ else 0
    have ha_sum : ∑ i ∈ Finset.Icc 1 n, i * a i = n := by
      have hbij : ∑ j : Fin n, (j.1 + 1) * a (j.1 + 1) = ∑ i ∈ Finset.Icc 1 n, i * a i :=
        Finset.sum_bij (fun (j : Fin n) _ ↦ j.1 + 1)
          (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
          (fun i hi ↦ ⟨⟨i - 1, by have := Finset.mem_Icc.mp hi; omega⟩, Finset.mem_univ _,
            by have := Finset.mem_Icc.mp hi; dsimp; omega⟩) (fun _ _ ↦ rfl)
      refine hbij.symm.trans ((Finset.sum_congr rfl fun j _ ↦ ?_).trans hq)
      dsimp only [a]; rw [dite_eq_left ⟨by omega, by have := j.2; omega⟩]; rfl
    have hfac_j (j : Fin n) :
        poissonMeasure (lam ⟨j.1 + 1, Nat.succ_pos j.1⟩) {q j} =
          ENNReal.ofReal (Real.exp (-(lam ⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℝ))) *
          ENNReal.ofReal (((irreducibleCount (j.1 + 1) r : ℝ) * x ^ (j.1 + 1) /
              (((j.1 + 1)! : ℝ) ^ 2)) ^ q j / ((q j)! : ℝ)) := by
      rw [poissonMeasure_singleton, ← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1
      have hlam_coe : ((lam ⟨j.1 + 1, Nat.succ_pos j.1⟩ : ℝ≥0) : ℝ) =
          (irreducibleCount (j.1 + 1) r : ℝ) * x ^ (j.1 + 1) / (((j.1 + 1)! : ℝ) ^ 2) :=
        Real.coe_toNNReal _ (by positivity)
      rw [hlam_coe]; ring
    have hx_prod : ∏ j : Fin n, (x ^ (j.1 + 1)) ^ q j = x ^ n := by
      suffices h : ∏ j ∈ Finset.univ, (x ^ (j.1 + 1)) ^ q j =
          x ^ ∑ j ∈ Finset.univ, (j.1 + 1) * q j from h.trans (congrArg (x ^ ·) hq)
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj, ← pow_mul, ih, ← pow_add]
    have hspec := magicSquareCountWithSpectrum_cast_eq hr ha_sum
    have hprod_icc :
        ∏ j : Fin n, (((irreducibleCount (j.1 + 1) r : ℝ) * x ^ (j.1 + 1) /
            (((j.1 + 1)! : ℝ) ^ 2)) ^ q j / ((q j)! : ℝ)) =
        (x ^ n * ((n ! : ℝ) ^ 2)⁻¹) * (magicSquareCountWithSpectrum n r a : ℝ) := by
      rw [hspec]
      have hre : ∏ j : Fin n, (((irreducibleCount (j.1 + 1) r : ℝ) * x ^ (j.1 + 1) /
            (((j.1 + 1)! : ℝ) ^ 2)) ^ q j / ((q j)! : ℝ)) =
          (∏ j : Fin n, (x ^ (j.1 + 1)) ^ q j) *
            ((∏ j : Fin n, (irreducibleCount (j.1 + 1) r : ℝ) ^ q j) /
              ∏ j : Fin n, (((j.1 + 1)! : ℝ) ^ (2 * q j) * ((q j)! : ℝ))) := by
        rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [div_pow, mul_pow, ← pow_mul]; ring
      have hnum : ∏ j : Fin n, (irreducibleCount (j.1 + 1) r : ℝ) ^ q j =
          ∏ i ∈ Finset.Icc 1 n, (irreducibleCount i r : ℝ) ^ a i :=
        Finset.prod_bij (fun (j : Fin n) _ ↦ j.1 + 1)
          (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
          (fun i hi ↦ ⟨⟨i - 1, by have := Finset.mem_Icc.mp hi; omega⟩, Finset.mem_univ _,
            by have := Finset.mem_Icc.mp hi; dsimp; omega⟩)
          (fun j _ ↦ by dsimp only [a]; rw [dite_eq_left ⟨by omega, by have := j.2; omega⟩]; rfl)
      have hden : ∏ j : Fin n, (((j.1 + 1)! : ℝ) ^ (2 * q j) * ((q j)! : ℝ)) =
          ∏ i ∈ Finset.Icc 1 n, ((i ! : ℝ) ^ (2 * a i) * ((a i)! : ℝ)) :=
        Finset.prod_bij (fun (j : Fin n) _ ↦ j.1 + 1)
          (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
          (fun i hi ↦ ⟨⟨i - 1, by have := Finset.mem_Icc.mp hi; omega⟩, Finset.mem_univ _,
            by have := Finset.mem_Icc.mp hi; dsimp; omega⟩)
          (fun j _ ↦ by dsimp only [a]; rw [dite_eq_left ⟨by omega, by have := j.2; omega⟩]; rfl)
      have hn0 : ((n ! : ℝ) ^ 2) ≠ 0 := by positivity
      rw [hre, hx_prod, hnum, hden]; field_simp [hn0]
    have hprod_ofReal :
        (∏ j : Fin n, ENNReal.ofReal (((irreducibleCount (j.1 + 1) r : ℝ) * x ^ (j.1 + 1) /
          (((j.1 + 1)! : ℝ) ^ 2)) ^ q j / ((q j)! : ℝ))) =
        ENNReal.ofReal (∏ j : Fin n, (((irreducibleCount (j.1 + 1) r : ℝ) * x ^ (j.1 + 1) /
          (((j.1 + 1)! : ℝ) ^ 2)) ^ q j / ((q j)! : ℝ))) :=
      (ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ by positivity).symm
    simp_rw [hfac_j]; rw [Finset.prod_mul_distrib, hprod_ofReal, hprod_icc,
      ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hP_S : P' S = cExp * (magicSquareCount n r : ℝ≥0∞) := by
    let V := Finset.univ.filter fun a : Fin n → Fin (n + 1) ↦ ∑ j : Fin n, (j.1 + 1) * (a j : ℕ) = n
    have hS_union : S = ⋃ a ∈ V, proj ⁻¹' {fun j ↦ (a j : ℕ)} := by
      ext ω; simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage,
        Set.mem_singleton_iff, funext_iff, V, Finset.mem_filter, Finset.mem_univ, true_and, proj]
      refine ⟨fun hω ↦ ⟨fun j ↦ ⟨ω ⟨j.1 + 1, Nat.succ_pos j.1⟩, ?_⟩, hω, fun _ ↦ rfl⟩,
        fun ⟨a, ha, hω⟩ ↦ (Finset.sum_congr rfl fun j _ ↦ by rw [hω j]).trans ha⟩
      have hle := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hω.le
      nlinarith
    rw [hS_union, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
        hab (funext fun j ↦ Fin.ext ((congrFun h1 j).symm.trans (congrFun h2 j))))
      (fun _ _ ↦ hproj_meas (measurableSet_singleton _))]
    have hsum_V : ∑ a ∈ V, P' (proj ⁻¹' {fun j ↦ (a j : ℕ)}) =
        cExp * ENNReal.ofReal
          (∑ a ∈ V, (magicSquareCountWithSpectrum n r (extendCycleVec n a) : ℝ)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _), Finset.mul_sum]
      exact Finset.sum_congr rfl fun a ha ↦ hterm_q (fun j ↦ (a j : ℕ)) (Finset.mem_filter.mp ha).2
    have htot : ∑ a ∈ V, (magicSquareCountWithSpectrum n r (extendCycleVec n a) : ℝ) =
        (magicSquareCount n r : ℝ) := by
      have hq := congrArg (PowerSeries.coeff n)
        (magicSquareCycleIndexSeries_eq_sum_counts ℚ hr (fun _ ↦ 1))
      rw [coeff_magicSquareCycleIndexSeries, PowerSeries.coeff_mk] at hq
      simp only [Algebra.algebraMap_self, RingHom.id_apply, one_pow, Finset.prod_const_one,
        Finset.sum_const, Finset.card_univ, ← magicSquareCount_def, nsmul_eq_mul, mul_one] at hq
      have hnat : magicSquareCount n r =
          ∑ a : Fin n → Fin (n + 1), magicSquareCountWithSpectrum n r (extendCycleVec n a) := by
        have h1 := congrArg (fun z : ℚ ↦ ((n ! : ℚ) ^ 2) * z) hq
        have hne : ((n ! : ℚ) ^ 2) ≠ 0 := by positivity
        rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hne, one_mul, one_mul] at h1
        exact_mod_cast h1
      have hreal : (magicSquareCount n r : ℝ) =
          ∑ a : Fin n → Fin (n + 1),
            (magicSquareCountWithSpectrum n r (extendCycleVec n a) : ℝ) := by
        exact_mod_cast hnat
      rw [← Finset.sum_filter_of_ne (p := fun a : Fin n → Fin (n + 1) ↦
          ∑ j : Fin n, (j.1 + 1) * (a j : ℕ) = n) (fun a _ hnz ↦ by_contra fun hnmem ↦ by
        apply hnz
        have hne : ∑ i ∈ Finset.Icc 1 n, i * extendCycleVec n a i ≠ n := fun heq ↦ by
          apply hnmem
          have hbij : ∑ j : Fin n, (j.1 + 1) * extendCycleVec n a (j.1 + 1) =
              ∑ i ∈ Finset.Icc 1 n, i * extendCycleVec n a i :=
            Finset.sum_bij (fun (j : Fin n) _ ↦ j.1 + 1)
              (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              (fun _ _ _ _ h ↦ Fin.ext (by omega))
              (fun i hi ↦ ⟨⟨i - 1, by have := Finset.mem_Icc.mp hi; omega⟩, Finset.mem_univ _,
                by have := Finset.mem_Icc.mp hi; dsimp; omega⟩) (fun _ _ ↦ rfl)
          refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (hbij.trans heq)
          rw [extendCycleVec_def, dite_eq_left ⟨by omega, by have := j.2; omega⟩]; rfl
        rw [magicSquareCountWithSpectrum_eq_zero_of_sum_ne hr hne, Nat.cast_zero])] at hreal
      exact hreal.symm
    rw [hsum_V, htot, ENNReal.ofReal_natCast]
  have hcExp_pos : 0 < cExp :=
    ENNReal.mul_pos
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hcExp_top : cExp ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  refine ⟨?_, Measure.ext_of_singleton fun q ↦ ?_⟩
  · rw [hP_S]
    exact ENNReal.mul_pos hcExp_pos.ne' (Nat.cast_ne_zero.mpr (magicSquareCount_pos n r).ne')
  · rw [Measure.map_apply hproj_meas (measurableSet_singleton q),
      ProbabilityTheory.cond_apply hS_meas,
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton q),
      show (fun (A : MagicSquare n r) (j : Fin n) ↦ componentCount A (j.1 + 1)) ⁻¹' {q} =
        {A | ∀ j : Fin n, componentCount A (j.1 + 1) = q j} by ext A; simp [funext_iff]]
    by_cases hq : ∑ j : Fin n, (j.1 + 1) * q j = n
    · have hinter : S ∩ proj ⁻¹' {q} = proj ⁻¹' {q} := Set.inter_eq_right.mpr fun ω hω ↦ by
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
        change ∑ j : Fin n, (j.1 + 1) * proj ω j = n; rw [hω, hq]
      rw [hinter, hP_S, hterm_q q hq, ENNReal.mul_inv (Or.inl hcExp_pos.ne') (Or.inl hcExp_top),
        mul_comm (cExp⁻¹), mul_assoc, ← mul_assoc cExp⁻¹,
        ENNReal.inv_mul_cancel hcExp_pos.ne' hcExp_top,
        one_mul, ENNReal.ofReal_natCast, uniformMagicSquare_apply, div_eq_mul_inv, mul_comm]
      congr 2
      rw [magicSquareCountWithSpectrum_def, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      refine congrArg Finset.card ?_
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq]
      refine ⟨fun h j ↦ ?_, fun h i hi ↦ ?_⟩
      · have hj := h (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        simpa [show 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ n by omega] using hj
      · obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi; rw [dite_eq_left ⟨hi1, hin⟩]
        simpa [Nat.sub_add_cancel hi1] using h ⟨i - 1, by omega⟩
    · have hinter : S ∩ proj ⁻¹' {q} = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hS hq'; apply hq
        exact (Finset.sum_congr rfl fun j _ ↦ by
          have := congrFun hq' j; dsimp only [proj] at this; rw [← this]).trans hS
      have hrhs_empty :
          {A : MagicSquare n r | ∀ j : Fin n, componentCount A (j.1 + 1) = q j} = ∅ := by
        ext A; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro hA; apply hq
        have hbij : ∑ j : Fin n, (j.1 + 1) * componentCount A (j.1 + 1) =
            ∑ i ∈ Finset.Icc 1 n, i * componentCount A i :=
          Finset.sum_bij (fun (j : Fin n) _ ↦ j.1 + 1)
            (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
            (fun i hi ↦ ⟨⟨i - 1, by have := Finset.mem_Icc.mp hi; omega⟩, Finset.mem_univ _,
              by have := Finset.mem_Icc.mp hi; dsimp; omega⟩) (fun _ _ ↦ rfl)
        exact (Finset.sum_congr rfl fun j _ ↦ congrArg ((j.1 + 1) * ·) (hA j).symm).trans
          (hbij.trans (sum_mul_componentCount_eq hr A))
      rw [hinter, hrhs_empty, measure_empty, mul_zero, measure_empty]

/-- **Logarithmic Condition for `r = 2` (`main.tex` L207)**: the component-count spectra of
uniformly random `2`-regular magical squares satisfy `SatisfiesLogarithmicCondition` with
$\theta = 1/2$, $Z_1 \sim \mathrm{Poisson}(1)$, and $Z_i \sim \mathrm{Poisson}(1 / (2i))$ for
$i \ge 2$. -/
theorem magicSquareTwo_satisfiesLogarithmicCondition :
    SatisfiesLogarithmicCondition fun n ↦
      (uniformMagicSquare n 2).map (fun A i ↦ componentCount A i) := by
  refine ⟨fun n ↦ ⟨by
      rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩,
    fun n ↦ ?_, ?_⟩
  · have hsum_m : Measurable (fun c : ℕ → ℕ ↦ ∑ i ∈ Finset.Icc 1 n, i * c i) := by fun_prop
    rw [ae_iff]; dsimp only
    have hs_m : MeasurableSet {c : ℕ → ℕ | ¬∑ i ∈ Finset.Icc 1 n, i * c i = n} :=
      hsum_m (MeasurableSet.of_discrete (s := {n}ᶜ))
    rw [Measure.map_apply (measurable_of_countable _) hs_m]
    have hpre : (fun (A : MagicSquare n 2) i ↦ componentCount A i) ⁻¹'
        {c | ∑ i ∈ Finset.Icc 1 n, i * c i ≠ n} = ∅ := by
      ext A; simp [sum_mul_componentCount_eq (by decide : 1 ≤ 2) A]
    rw [hpre, measure_empty]
  · let lam : ℕ+ → ℝ≥0 := fun i ↦
      Real.toNNReal ((irreducibleCount i 2 : ℝ) * (1 : ℝ) ^ (i : ℕ) / (((i : ℕ)! : ℝ) ^ 2))
    let P' : Measure (ℕ+ → ℕ) := Measure.infinitePi fun i : ℕ+ ↦ poissonMeasure (lam i)
    let Z : ℕ+ → (ℕ+ → ℕ) → ℕ := fun i ω ↦ ω i
    have hlam_ge2 (i : ℕ+) (hi : 2 ≤ (i : ℕ)) : ((lam i : ℝ≥0) : ℝ) = 1 / (2 * (i : ℝ)) := by
      have h1 : (irreducibleCount i 2 : ℝ) * (1 : ℝ) ^ (i : ℕ) / (((i : ℕ)! : ℝ) ^ 2) =
          1 / (2 * (i : ℝ)) := by
        rw [one_pow, mul_one]
        have hq := msRateQ_eq_irred i.1 i.2
        have hr := congrArg (Rat.cast : ℚ → ℝ) hq
        have hi_le : 2 ≤ i.1 := hi
        have hi_ne : i.1 ≠ 1 := by omega
        rw [msRateQ, ite_eq_right hi_ne, ite_eq_left hi_le] at hr
        push_cast at hr; exact hr.symm
      rw [show ((lam i : ℝ≥0) : ℝ) =
        ((Real.toNNReal
          ((irreducibleCount i 2 : ℝ) * (1 : ℝ) ^ (i : ℕ) / (((i : ℕ)! : ℝ) ^ 2)) : ℝ≥0) : ℝ)
        from rfl, h1, Real.coe_toNNReal _ (by positivity)]
    have hcond (n : ℕ) :=
      cond_infinitePi_poissonMeasure_eq_uniformMagicSquare (by decide : 1 ≤ 2) one_pos n
    refine ⟨ℕ+ → ℕ, inferInstance, P', Z, 1 / 2, inferInstance, fun i ↦ measurable_pi_apply i,
      iIndepFun_infinitePi (fun _ ↦ measurable_id), fun n ↦ (hcond n).1, fun n ↦ ?_, by norm_num,
      ?_, ?_, ?_⟩
    · have hproj_c : Measurable (fun (c : ℕ → ℕ) (j : Fin n) ↦ c (j.1 + 1)) :=
        Measurable.of_eval fun j ↦ measurable_pi_apply (j.1 + 1)
      rw [Measure.map_map hproj_c (measurable_of_countable _)]
      exact (hcond n).2
    · have htend : Tendsto (fun i : ℕ+ ↦ (1 / 2 : ℝ) * Real.exp (-(1 / (2 * (i : ℝ)))))
          atTop (𝓝 (1 / 2)) := by
        have hi_nat : Tendsto (fun i : ℕ+ ↦ (i : ℕ)) atTop atTop :=
          tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr
            ⟨⟨max b 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right b 1)⟩,
              fun i hi ↦ le_trans (le_max_left b 1) hi⟩
        have hcoe : Tendsto (fun i : ℕ+ ↦ 2 * (i : ℝ)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.comp hi_nat).const_mul_atTop (by norm_num)
        have h0 : Tendsto (fun i : ℕ+ ↦ -(1 / (2 * (i : ℝ)))) atTop (𝓝 0) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hcoe).neg
        simpa only [Function.comp_def, Real.exp_zero, mul_one] using
          ((Real.continuous_exp.tendsto 0).comp h0).const_mul (1 / 2 : ℝ)
      refine htend.congr' ?_
      filter_upwards [eventually_ge_atTop (⟨2, by decide⟩ : ℕ+)] with i hi
      have hmap : P'.real {ω | Z i ω = 1} = (poissonMeasure (lam i)).real {1} := by
        have h := Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton 1) (μ := P')
        rw [Measure.infinitePi_map_eval] at h
        rw [Measure.real]; exact congrArg ENNReal.toReal h.symm
      rw [hmap, poissonMeasure_real_singleton, hlam_ge2 i hi, pow_one, Nat.factorial_one,
        Nat.cast_one, div_one]
      have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.ne_zero
      field_simp [hi0]
    · refine Eventually.of_forall fun i ↦ ?_
      have hint := TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (lam i) zero_le_one
      simp only [Real.rpow_one] at hint
      rw [← Measure.infinitePi_map_eval (fun j : ℕ+ ↦ poissonMeasure (lam j)) i] at hint
      exact (integrable_map_measure (by fun_prop) (measurable_pi_apply i).aemeasurable).mp hint
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (⟨2, by decide⟩ : ℕ+)] with i hi
      have hint_eq : ∫ ω, (Z i ω : ℝ) ∂P' = ∫ k : ℕ, (k : ℝ) ∂poissonMeasure (lam i) := by
        have h := integral_map (μ := P') (measurable_pi_apply i).aemeasurable
          AEStronglyMeasurable.of_discrete (f := fun k : ℕ ↦ (k : ℝ))
        rw [Measure.infinitePi_map_eval] at h; exact h.symm
      rw [hint_eq, TauCeti.Probability.integral_natCast_poissonMeasure (lam i), hlam_ge2 i hi]
      have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.ne_zero
      field_simp [hi0]

end ConditionalPoisson

end Papers.arxiv_2410_10334.MagicSquare

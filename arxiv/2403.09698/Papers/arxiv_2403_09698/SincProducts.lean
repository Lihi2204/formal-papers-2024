module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos A. Pérez Aparicio, "New
   Generalizations of Morrie's Law and the Euler Product Formula", arXiv:2403.09698 (v1),
   https://arxiv.org/abs/2403.09698v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexSinc
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Trigonometric and Cosine-Sum Infinite Products for the Sinc Function

This module formalizes Section 3 (Equations (8), (9), (10), and Example 2 / Equation (15)) of
Carlos A. Pérez Aparicio, *New Generalizations of Morrie's Law and the Euler Product Formula*
(`arXiv:2403.09698v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_09698.qTrigSincProd_hasProd_complex`,
  `Papers.arxiv_2403_09698.qTrigSincProd_complex`,
  `Papers.arxiv_2403_09698.tendsto_prod_range_qTrigSincProd_complex`,
  `Papers.arxiv_2403_09698.qTrigSincProd_int_hasProd_complex`,
  `Papers.arxiv_2403_09698.qTrigSincProd_int_complex`,
  `Papers.arxiv_2403_09698.qTrigSincProd_hasProd_real`,
  `Papers.arxiv_2403_09698.qTrigSincProd_real`,
  `Papers.arxiv_2403_09698.tendsto_prod_range_qTrigSincProd_real`,
  `Papers.arxiv_2403_09698.qTrigSincProd_int_hasProd_real`,
  `Papers.arxiv_2403_09698.qTrigSincProd_int_real`:
  Exponential-trigonometric infinite product for `sin z / z` with integer base `q ≥ 2` (and
  `q > 2` corollaries) over `ℂ` and `ℝ`.
* `Papers.arxiv_2403_09698.qTrigSincProd_three_hasProd_complex`,
  `Papers.arxiv_2403_09698.qTrigSincProd_three_complex`,
  `Papers.arxiv_2403_09698.qTrigSincProd_three_hasProd_real`,
  `Papers.arxiv_2403_09698.qTrigSincProd_three_real`:
  Base-3 specialization (`q = 3`) of the exponential-trigonometric infinite product over `ℂ` and
  `ℝ`.
* `Papers.arxiv_2403_09698.qSinCscSincProd_hasProd_complex`,
  `Papers.arxiv_2403_09698.qSinCscSincProd_complex`,
  `Papers.arxiv_2403_09698.tendsto_prod_range_qSinCscSincProd_complex`,
  `Papers.arxiv_2403_09698.qSinCscSincProd_int_hasProd_complex`,
  `Papers.arxiv_2403_09698.qSinCscSincProd_int_complex`,
  `Papers.arxiv_2403_09698.qSinCscSincProd_hasProd_real`,
  `Papers.arxiv_2403_09698.qSinCscSincProd_real`,
  `Papers.arxiv_2403_09698.tendsto_prod_range_qSinCscSincProd_real`,
  `Papers.arxiv_2403_09698.qSinCscSincProd_int_hasProd_real`,
  `Papers.arxiv_2403_09698.qSinCscSincProd_int_real`:
  Telescoping $q$-sine-cosecant infinite product for `sin z / z` with integer base `q ≥ 2` (and
  `q > 2` corollaries) over `ℂ` and `ℝ`.
* `Papers.arxiv_2403_09698.hasProd_qCosSum_complex`,
  `Papers.arxiv_2403_09698.qCosSumSincProd_hasProd_complex`,
  `Papers.arxiv_2403_09698.qCosSumSincProd_complex`,
  `Papers.arxiv_2403_09698.tendsto_prod_range_qCosSum_complex`,
  `Papers.arxiv_2403_09698.qCosSumSincProd_int_hasProd_complex`,
  `Papers.arxiv_2403_09698.qCosSumSincProd_int_complex`,
  `Papers.arxiv_2403_09698.hasProd_qCosSum_real`,
  `Papers.arxiv_2403_09698.qCosSumSincProd_hasProd_real`,
  `Papers.arxiv_2403_09698.qCosSumSincProd_real`,
  `Papers.arxiv_2403_09698.tendsto_prod_range_qCosSum_real`,
  `Papers.arxiv_2403_09698.qCosSumSincProd_int_hasProd_real`,
  `Papers.arxiv_2403_09698.qCosSumSincProd_int_real`:
  Unconditional finite cosine-sum infinite product representation of `sinc z` and `sin z / z` for
  `q ≥ 1` (and integer `q > 2` corollaries) over `ℂ` and `ℝ`.

## Source correspondence

* `main.tex` (`arXiv:2403.09698v1`):
  - Section 3, Equation (8): `qTrigSincProd_hasProd_complex`, `qTrigSincProd_complex`,
    `tendsto_prod_range_qTrigSincProd_complex`, `qTrigSincProd_int_hasProd_complex`,
    `qTrigSincProd_int_complex`, `qTrigSincProd_hasProd_real`, `qTrigSincProd_real`,
    `tendsto_prod_range_qTrigSincProd_real`, `qTrigSincProd_int_hasProd_real`,
    `qTrigSincProd_int_real`.
  - Section 3, Equation (9): `qSinCscSincProd_hasProd_complex`, `qSinCscSincProd_complex`,
    `tendsto_prod_range_qSinCscSincProd_complex`, `qSinCscSincProd_int_hasProd_complex`,
    `qSinCscSincProd_int_complex`, `qSinCscSincProd_hasProd_real`, `qSinCscSincProd_real`,
    `tendsto_prod_range_qSinCscSincProd_real`, `qSinCscSincProd_int_hasProd_real`,
    `qSinCscSincProd_int_real`.
  - Section 3, Equation (10): `hasProd_qCosSum_complex`, `qCosSumSincProd_hasProd_complex`,
    `qCosSumSincProd_complex`, `tendsto_prod_range_qCosSum_complex`,
    `qCosSumSincProd_int_hasProd_complex`, `qCosSumSincProd_int_complex`, `hasProd_qCosSum_real`,
    `qCosSumSincProd_hasProd_real`, `qCosSumSincProd_real`, `tendsto_prod_range_qCosSum_real`,
    `qCosSumSincProd_int_hasProd_real`, `qCosSumSincProd_int_real`.
  - Section 3, Example 2 / Equation (15): `qTrigSincProd_three_hasProd_complex`,
    `qTrigSincProd_three_complex`, `qTrigSincProd_three_hasProd_real`,
    `qTrigSincProd_three_real`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_09698

open Filter PaperLib
open scoped Topology

/-! ### Analytic and Telescoping Helper Lemmas -/

private lemma prod_range_div_succ {G₀ : Type*} [CommGroupWithZero G₀] (f : ℕ → G₀)
    (hf : ∀ k : ℕ, f (k + 1) ≠ 0) (N : ℕ) (hN : 1 ≤ N) :
    ∏ k ∈ Finset.range N, f k / f (k + 1) = f 0 / f N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hfn : f n ≠ 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact hf m
    rw [Finset.prod_range_succ, ih, div_mul_div_cancel₀ hfn]

private lemma two_pow_le_two_mul_add_one_factorial (n : ℕ) :
    2 ^ n ≤ Nat.factorial (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by ring,
      Nat.factorial_succ, Nat.factorial_succ, pow_succ']
    exact mul_le_mul (by omega) (le_mul_of_one_le_of_le (by omega) ih)
      (Nat.zero_le _) (Nat.zero_le _)

private lemma norm_sinc_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.sinc w - 1‖ ≤ ‖w‖ ^ 2 := by
  let f : ℕ → ℂ := fun n ↦ (-1 : ℂ) ^ n * w ^ (2 * n) / (Nat.factorial (2 * n + 1) : ℂ)
  have hf_sum : HasSum (fun n : ℕ ↦ f (n + 1)) (Complex.sinc w - 1) := by
    have h := (hasSum_nat_add_iff' 1 (f := f)).mpr (Complex.hasSum_sinc w)
    simpa [f] using h
  have hgeom : Summable (fun n : ℕ ↦ ‖w‖ ^ 2 * (1 / 2 : ℝ) ^ (n + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _ |>.comp_injective
      Nat.succ_injective
  have hle : ∀ n : ℕ, ‖f (n + 1)‖ ≤ ‖w‖ ^ 2 * (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    simp only [f, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    have hpow : ‖w‖ ^ (2 * (n + 1)) ≤ ‖w‖ ^ 2 := by
      rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)
    have hfac : (2 : ℝ) ^ (n + 1) ≤ (Nat.factorial (2 * (n + 1) + 1) : ℝ) := by
      exact_mod_cast two_pow_le_two_mul_add_one_factorial (n + 1)
    have hfac_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
    rw [div_eq_mul_inv, one_div, inv_pow]
    exact mul_le_mul hpow (inv_anti₀ hfac_pos hfac) (by positivity) (sq_nonneg _)
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖f (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hgeom
  calc
    ‖Complex.sinc w - 1‖
      = ‖∑' n : ℕ, f (n + 1)‖ := by rw [hf_sum.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖f (n + 1)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ‖w‖ ^ 2 * (1 / 2 : ℝ) ^ (n + 1) :=
        Summable.tsum_le_tsum hle hnorm_sum hgeom
    _ = ‖w‖ ^ 2 := by
        rw [tsum_mul_left]
        have hhalf : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
          simp_rw [pow_succ']
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
        rw [hhalf, mul_one]

private lemma two_pow_le_succ_factorial (n : ℕ) :
    2 ^ n ≤ Nat.factorial (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ]
    nlinarith [Nat.factorial_pos (n + 1)]

private lemma norm_exp_sub_one_le {y : ℂ} (hy : ‖y‖ ≤ 1) :
    ‖Complex.exp y - 1‖ ≤ 2 * ‖y‖ := by
  let f : ℕ → ℂ := fun n ↦ y ^ n / (Nat.factorial n : ℂ)
  have hf_sum : HasSum (fun n : ℕ ↦ f (n + 1)) (Complex.exp y - 1) := by
    have h := (hasSum_nat_add_iff' 1 (f := f)).mpr
      (Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp y)
    simpa [f] using h
  have hgeom : Summable (fun n : ℕ ↦ ‖y‖ * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : ∀ n : ℕ, ‖f (n + 1)‖ ≤ ‖y‖ * (1 / 2 : ℝ) ^ n := by
    intro n
    simp only [f, norm_div, norm_pow, Complex.norm_natCast]
    have hpow : ‖y‖ ^ (n + 1) ≤ ‖y‖ := by
      rw [pow_succ']
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy)
    have hfac : (2 : ℝ) ^ n ≤ (Nat.factorial (n + 1) : ℝ) := by
      exact_mod_cast two_pow_le_succ_factorial n
    have hfac_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_eq_mul_inv, one_div, inv_pow]
    exact mul_le_mul hpow (inv_anti₀ hfac_pos hfac) (by positivity) (norm_nonneg _)
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖f (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hgeom
  calc
    ‖Complex.exp y - 1‖
      = ‖∑' n : ℕ, f (n + 1)‖ := by rw [hf_sum.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖f (n + 1)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ‖y‖ * (1 / 2 : ℝ) ^ n := Summable.tsum_le_tsum hle hnorm_sum hgeom
    _ = 2 * ‖y‖ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring

private lemma hasProd_div_succ_of_norm_sub_one_le {F : ℕ → ℂ}
    (hF_ne : ∀ k : ℕ, F (k + 1) ≠ 0)
    {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbound : ∃ K : ℕ, ∀ k ≥ K, ‖F k - 1‖ ≤ C * r ^ k) :
    HasProd (fun k : ℕ ↦ F k / F (k + 1)) (F 0) := by
  obtain ⟨K, hK⟩ := hbound
  have hgeom : Summable (fun k : ℕ ↦ C * r ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hF_lim : Filter.Tendsto F Filter.atTop (nhds 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨K, hK⟩) ?_
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  have hF_summ : Summable (fun k : ℕ ↦ ‖F k - 1‖) := by
    rw [← summable_nat_add_iff K]
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hK (k + K) (by omega))
      ((summable_nat_add_iff K).mpr hgeom)
  have hF_shift : Summable (fun k : ℕ ↦ ‖F (k + 1) - 1‖) :=
    (summable_nat_add_iff 1).mpr hF_summ
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (hF_lim.norm (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < ‖(1 : ℂ)‖)))
  have hterm_summ : Summable (fun k : ℕ ↦ ‖F k / F (k + 1) - 1‖) := by
    rw [← summable_nat_add_iff M]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (((hF_summ.add hF_shift).mul_left 2).comp_injective (add_left_injective M))
    dsimp
    have hnorm_ge : (1 / 2 : ℝ) ≤ ‖F (k + M + 1)‖ := by
      simpa [add_assoc] using hM (k + M + 1) (by omega)
    rw [div_sub_one (hF_ne (k + M)), norm_div, div_eq_mul_inv, mul_comm]
    have hinv : ‖F (k + M + 1)‖⁻¹ ≤ 2 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hnorm_ge
      simpa using h
    have hdiff : ‖F (k + M) - F (k + M + 1)‖ ≤ ‖F (k + M) - 1‖ + ‖F (k + M + 1) - 1‖ := by
      have h := norm_sub_le (F (k + M) - 1) (F (k + M + 1) - 1)
      simpa using h
    exact mul_le_mul hinv hdiff (norm_nonneg _) (by norm_num)
  have hmult : Multipliable (fun k : ℕ ↦ F k / F (k + 1)) := by
    have hdecomp :
        (fun k : ℕ ↦ F k / F (k + 1)) = fun k : ℕ ↦ 1 + (F k / F (k + 1) - 1) := by
      ext k
      ring
    rw [hdecomp]
    exact Complex.multipliable_one_add_of_summable (Summable.of_norm hterm_summ)
  refine hmult.hasProd_iff_tendsto_nat.mpr ?_
  have htend_div : Filter.Tendsto (fun N : ℕ ↦ F 0 / F N) Filter.atTop (nhds (F 0)) := by
    convert (tendsto_const_nhds (x := F 0)).div hF_lim one_ne_zero using 1
    simp
  refine htend_div.congr' ?_
  refine eventually_atTop.mpr ⟨1, fun N hN ↦ (prod_range_div_succ F hF_ne N hN).symm⟩

private lemma hasProd_real_of_complex {f : ℕ → ℝ} {a : ℝ}
    (h : HasProd (fun k : ℕ ↦ (f k : ℂ)) (a : ℂ)) : HasProd f a := by
  have hc := (Complex.continuous_re.tendsto (a : ℂ)).comp h
  rw [Complex.ofReal_re] at hc
  refine hc.congr fun s ↦ ?_
  simp [← Complex.ofReal_prod]

private lemma complex_ofReal_tan (x : ℝ) : (Real.tan x : ℂ) = Complex.tan x := by
  rw [Real.tan_eq_sin_div_cos, Complex.tan_eq_sin_div_cos, Complex.ofReal_div,
    Complex.ofReal_sin, Complex.ofReal_cos]

private lemma complex_sin_mul_nat_eq_zero {w : ℂ} (hw : Complex.sin w = 0) (n : ℕ) :
    Complex.sin ((n : ℂ) * w) = 0 := by
  rw [Complex.sin_eq_zero_iff] at hw ⊢
  obtain ⟨k, rfl⟩ := hw
  exact ⟨(n : ℤ) * k, by push_cast; ring⟩

/-! ### Section 3, Equation (8): Exponential-Trigonometric Product for `sin z / z` -/

private lemma tendsto_const_mul_zpow_neg_nat_zero {q : ℤ} (hq : 2 ≤ q) (c : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ c * (q : ℝ) ^ (-(k : ℤ))) Filter.atTop (nhds 0) := by
  have hqR_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq_inv_lt : (q : ℝ)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    exact Or.inr (by exact_mod_cast (by omega : 1 < q))
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (q : ℝ) ^ (-(k : ℤ))) Filter.atTop (nhds 0) := by
    simp_rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_inv_lt
  simpa using tendsto_const_nhds.mul hpow

private lemma qTrigSinc_term_eq_div {q : ℤ} (hq : 2 ≤ q) {z : ℂ} (hz : z ≠ 0)
    (hcos : ∀ k : ℕ, Complex.cos (z * (q : ℂ) ^ (-(k : ℤ))) ≠ 0) (k : ℕ) :
    (q : ℂ) ^ (-((q : ℤ) ^ k * ((k : ℤ) * (q - 1) + q))) *
        z ^ ((q - 1) * (q : ℤ) ^ k) *
        Complex.cos (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
        Complex.cos (z * (q : ℂ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k) *
        Complex.tan (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
        Complex.tan (z * (q : ℂ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k) =
      (((q : ℂ) ^ ((k : ℤ) * (q : ℤ) ^ k) *
          Complex.sin (z * (q : ℂ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k)) / z ^ ((q : ℤ) ^ k)) /
        (((q : ℂ) ^ (((k + 1 : ℕ) : ℤ) * (q : ℤ) ^ (k + 1)) *
          Complex.sin (z * (q : ℂ) ^ (-((k + 1 : ℕ) : ℤ))) ^ ((q : ℤ) ^ (k + 1))) /
          z ^ ((q : ℤ) ^ (k + 1))) := by
  have hqC : (q : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hcos_k : Complex.cos (z * (q : ℂ) ^ (-(k : ℤ))) ≠ 0 := hcos k
  have hcos_k1 : Complex.cos (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ≠ 0 := by
    have hexp : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by omega
    rw [hexp]
    exact hcos (k + 1)
  have htrig_k :
      Complex.cos (z * (q : ℂ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k) *
        Complex.tan (z * (q : ℂ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k) =
      Complex.sin (z * (q : ℂ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k) := by
    rw [← mul_zpow, Complex.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos_k]
  have htrig_k1 :
      Complex.cos (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
        Complex.tan (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) =
      Complex.sin (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) := by
    rw [← mul_zpow, Complex.tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos_k1]
  have hq_pow :
      (q : ℂ) ^ (-((q : ℤ) ^ k * ((k : ℤ) * (q - 1) + q))) =
        (q : ℂ) ^ ((k : ℤ) * (q : ℤ) ^ k) /
          (q : ℂ) ^ (((k + 1 : ℕ) : ℤ) * (q : ℤ) ^ (k + 1)) := by
    rw [← zpow_sub₀ hqC]
    congr 1
    push_cast
    rw [pow_succ]
    ring
  have hz_pow :
      z ^ ((q - 1) * (q : ℤ) ^ k) =
        z ^ ((q : ℤ) ^ (k + 1)) / z ^ ((q : ℤ) ^ k) := by
    rw [← zpow_sub₀ hz]
    congr 1
    rw [pow_succ]
    ring
  have hsin_pow :
      Complex.sin (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) =
        (Complex.sin (z * (q : ℂ) ^ (-((k + 1 : ℕ) : ℤ))) ^ ((q : ℤ) ^ (k + 1)))⁻¹ := by
    have hexp : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_neg]
  calc
    (q : ℂ) ^ (-((q : ℤ) ^ k * ((k : ℤ) * (q - 1) + q))) *
        z ^ ((q - 1) * (q : ℤ) ^ k) *
        Complex.cos (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
        Complex.cos (z * (q : ℂ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k) *
        Complex.tan (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
        Complex.tan (z * (q : ℂ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k)
      = (q : ℂ) ^ (-((q : ℤ) ^ k * ((k : ℤ) * (q - 1) + q))) *
          z ^ ((q - 1) * (q : ℤ) ^ k) *
          (Complex.cos (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
            Complex.tan (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1)))) *
          (Complex.cos (z * (q : ℂ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k) *
            Complex.tan (z * (q : ℂ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k)) := by ring
    _ = ((q : ℂ) ^ ((k : ℤ) * (q : ℤ) ^ k) /
            (q : ℂ) ^ (((k + 1 : ℕ) : ℤ) * (q : ℤ) ^ (k + 1))) *
          (z ^ ((q : ℤ) ^ (k + 1)) / z ^ ((q : ℤ) ^ k)) *
          (Complex.sin (z * (q : ℂ) ^ (-((k + 1 : ℕ) : ℤ))) ^ ((q : ℤ) ^ (k + 1)))⁻¹ *
          Complex.sin (z * (q : ℂ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k) := by
        rw [htrig_k, htrig_k1, hq_pow, hz_pow, hsin_pow]
    _ = (((q : ℂ) ^ ((k : ℤ) * (q : ℤ) ^ k) *
            Complex.sin (z * (q : ℂ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k)) / z ^ ((q : ℤ) ^ k)) /
          (((q : ℂ) ^ (((k + 1 : ℕ) : ℤ) * (q : ℤ) ^ (k + 1)) *
            Complex.sin (z * (q : ℂ) ^ (-((k + 1 : ℕ) : ℤ))) ^ ((q : ℤ) ^ (k + 1))) /
            z ^ ((q : ℤ) ^ (k + 1))) := by
        simp only [div_eq_mul_inv, mul_inv, inv_inv]
        ring

private lemma norm_qTrigSinc_potential_sub_one_le {q : ℤ} (hq : 2 ≤ q) {z : ℂ} (hz : z ≠ 0) :
    ∃ K : ℕ, ∀ k ≥ K,
      ‖((q : ℂ) ^ ((k : ℤ) * (q : ℤ) ^ k) *
          Complex.sin (z * (q : ℂ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k)) / z ^ ((q : ℤ) ^ k) - 1‖ ≤
        3 * ‖z‖ ^ 2 * (1 / 2 : ℝ) ^ k := by
  have hqC : (q : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hqR_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    ((tendsto_const_mul_zpow_neg_nat_zero hq ‖z‖).eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp
    ((tendsto_const_mul_zpow_neg_nat_zero hq (‖z‖ ^ 2)).eventually_le_const
      (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  let w : ℂ := z * (q : ℂ) ^ (-(k : ℤ))
  have hw_ne : w ≠ 0 := mul_ne_zero hz (zpow_ne_zero _ hqC)
  have hq_nat : (q.natAbs : ℤ) = q := Int.natAbs_of_nonneg (by omega)
  have hpow_eq : (q : ℤ) ^ k = ((q.natAbs ^ k : ℕ) : ℤ) := by
    rw [Nat.cast_pow, hq_nat]
  have hF_sinc :
      ((q : ℂ) ^ ((k : ℤ) * (q : ℤ) ^ k) *
          Complex.sin w ^ ((q : ℤ) ^ k)) / z ^ ((q : ℤ) ^ k) =
        Complex.sinc w ^ (q.natAbs ^ k) := by
    have hsinc_w : Complex.sinc w = (q : ℂ) ^ k * Complex.sin w / z := by
      rw [Complex.sinc_of_ne_zero hw_ne]
      simp only [w, zpow_neg, zpow_natCast]
      field_simp [hz, pow_ne_zero k hqC]
    rw [hsinc_w, div_pow, mul_pow, ← pow_mul]
    simp only [hpow_eq, zpow_natCast]
    have hq_exp : ((k : ℤ) * ((q.natAbs ^ k : ℕ) : ℤ)) = ((k * q.natAbs ^ k : ℕ) : ℤ) := by
      rw [Nat.cast_mul]
    rw [hq_exp, zpow_natCast]
  have hw_norm : ‖w‖ = ‖z‖ * (q : ℝ) ^ (-(k : ℤ)) := by
    simp [w, abs_of_pos hqR_pos]
  have hw_le_half : ‖w‖ ≤ 1 / 2 := hw_norm ▸ hK₁ k (le_trans (le_max_left _ _) hk)
  have hw_le_one : ‖w‖ ≤ 1 := le_trans hw_le_half (by norm_num)
  have hsinc_sub : ‖Complex.sinc w - 1‖ ≤ ‖w‖ ^ 2 := norm_sinc_sub_one_le hw_le_one
  have hsinc_half : ‖Complex.sinc w - 1‖ ≤ 1 / 2 := by
    have hsq : ‖w‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_le_half 2
    linarith
  have hsinc_ne : Complex.sinc w ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, norm_one] at hsinc_half
    linarith
  have hlog_bound : ‖Complex.log (Complex.sinc w)‖ ≤ (3 / 2 : ℝ) * ‖w‖ ^ 2 := by
    have h := Complex.norm_log_one_add_half_le_self hsinc_half
    rw [add_sub_cancel] at h
    exact le_trans h (mul_le_mul_of_nonneg_left hsinc_sub (by norm_num))
  let y : ℂ := ((q.natAbs ^ k : ℕ) : ℂ) * Complex.log (Complex.sinc w)
  have hF_exp :
      ((q : ℂ) ^ ((k : ℤ) * (q : ℤ) ^ k) *
          Complex.sin w ^ ((q : ℤ) ^ k)) / z ^ ((q : ℤ) ^ k) =
        Complex.exp y := by
    rw [hF_sinc, ← Complex.exp_log hsinc_ne, ← Complex.exp_nat_mul]
  have hq_nat_R : (q.natAbs : ℝ) = q := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
  have hy_bound : ‖y‖ ≤ (3 / 2 : ℝ) * ‖z‖ ^ 2 * (q : ℝ) ^ (-(k : ℤ)) := by
    rw [norm_mul, Complex.norm_natCast, Nat.cast_pow, hq_nat_R]
    have hmul := mul_le_mul_of_nonneg_left hlog_bound (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ k)
    refine le_trans hmul ?_
    rw [hw_norm, mul_pow]
    have hpow_id : (q : ℝ) ^ k * ((q : ℝ) ^ (-(k : ℤ))) ^ 2 = (q : ℝ) ^ (-(k : ℤ)) := by
      rw [← zpow_natCast (q : ℝ) k, ← zpow_natCast ((q : ℝ) ^ (-(k : ℤ))) 2,
        ← zpow_mul, ← zpow_add₀ hqR_pos.ne']
      congr 1
      ring
    exact le_of_eq (by linear_combination (3 / 2 : ℝ) * ‖z‖ ^ 2 * hpow_id)
  have hz2_le_half : ‖z‖ ^ 2 * (q : ℝ) ^ (-(k : ℤ)) ≤ 1 / 2 :=
    hK₂ k (le_trans (le_max_right _ _) hk)
  have hy_le_one : ‖y‖ ≤ 1 := by linarith
  have hpow_half : (q : ℝ) ^ (-(k : ℤ)) ≤ (1 / 2 : ℝ) ^ k := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num)
      (by exact_mod_cast hq) k)
  calc
    ‖((q : ℂ) ^ ((k : ℤ) * (q : ℤ) ^ k) *
          Complex.sin w ^ ((q : ℤ) ^ k)) / z ^ ((q : ℤ) ^ k) - 1‖
      = ‖Complex.exp y - 1‖ := by rw [hF_exp]
    _ ≤ 2 * ‖y‖ := norm_exp_sub_one_le hy_le_one
    _ ≤ 2 * ((3 / 2 : ℝ) * ‖z‖ ^ 2 * (q : ℝ) ^ (-(k : ℤ))) := by linarith
    _ = 3 * ‖z‖ ^ 2 * (q : ℝ) ^ (-(k : ℤ)) := by ring
    _ ≤ 3 * ‖z‖ ^ 2 * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left hpow_half (by positivity)

/-- Exponential-trigonometric infinite product formula for `Complex.sin z / z` with integer base
`2 ≤ q` (as `HasProd`). -/
theorem qTrigSincProd_hasProd_complex {q : ℤ} (hq : 2 ≤ q) {z : ℂ} (hz : z ≠ 0)
    (hcos : ∀ k : ℕ, Complex.cos (z * (q : ℂ) ^ (-(k : ℤ))) ≠ 0)
    (hsin : ∀ k : ℕ, Complex.sin (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ≠ 0) :
    HasProd
      (fun k : ℕ ↦
        (q : ℂ) ^ (-((q : ℤ) ^ k * ((k : ℤ) * (q - 1) + q))) *
          z ^ ((q - 1) * (q : ℤ) ^ k) *
          Complex.cos (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
          Complex.cos (z * (q : ℂ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k) *
          Complex.tan (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
          Complex.tan (z * (q : ℂ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k))
      (Complex.sin z / z) := by
  have hqC : (q : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  let F : ℕ → ℂ := fun k ↦
    ((q : ℂ) ^ ((k : ℤ) * (q : ℤ) ^ k) *
      Complex.sin (z * (q : ℂ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k)) / z ^ ((q : ℤ) ^ k)
  have hF0 : F 0 = Complex.sin z / z := by
    simp [F]
  have hF_ne : ∀ k : ℕ, F (k + 1) ≠ 0 := by
    intro k
    have hsin_k : Complex.sin (z * (q : ℂ) ^ (-((k + 1 : ℕ) : ℤ))) ≠ 0 := by
      have hexp : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by omega
      rw [hexp]
      exact hsin k
    exact div_ne_zero (mul_ne_zero (zpow_ne_zero _ hqC) (zpow_ne_zero _ hsin_k))
      (zpow_ne_zero _ hz)
  simp_rw [qTrigSinc_term_eq_div hq hz hcos]
  change HasProd (fun k : ℕ ↦ F k / F (k + 1)) (Complex.sin z / z)
  rw [← hF0]
  exact hasProd_div_succ_of_norm_sub_one_le hF_ne (by norm_num) (by norm_num)
    (norm_qTrigSinc_potential_sub_one_le hq hz)

/-- Exponential-trigonometric infinite product formula for `Complex.sin z / z` with integer base
`2 ≤ q` (as `∏'`). -/
theorem qTrigSincProd_complex {q : ℤ} (hq : 2 ≤ q) {z : ℂ} (hz : z ≠ 0)
    (hcos : ∀ k : ℕ, Complex.cos (z * (q : ℂ) ^ (-(k : ℤ))) ≠ 0)
    (hsin : ∀ k : ℕ, Complex.sin (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ≠ 0) :
    ∏' k : ℕ,
      (q : ℂ) ^ (-((q : ℤ) ^ k * ((k : ℤ) * (q - 1) + q))) *
        z ^ ((q - 1) * (q : ℤ) ^ k) *
        Complex.cos (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
        Complex.cos (z * (q : ℂ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k) *
        Complex.tan (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
        Complex.tan (z * (q : ℂ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k) =
      Complex.sin z / z :=
  (qTrigSincProd_hasProd_complex hq hz hcos hsin).tprod_eq

/-- Partial-product convergence for the exponential-trigonometric product for `Complex.sin z / z`
with integer base `2 ≤ q`. -/
theorem tendsto_prod_range_qTrigSincProd_complex {q : ℤ} (hq : 2 ≤ q) {z : ℂ} (hz : z ≠ 0)
    (hcos : ∀ k : ℕ, Complex.cos (z * (q : ℂ) ^ (-(k : ℤ))) ≠ 0)
    (hsin : ∀ k : ℕ, Complex.sin (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ≠ 0) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∏ k ∈ Finset.range N,
        (q : ℂ) ^ (-((q : ℤ) ^ k * ((k : ℤ) * (q - 1) + q))) *
          z ^ ((q - 1) * (q : ℤ) ^ k) *
          Complex.cos (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
          Complex.cos (z * (q : ℂ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k) *
          Complex.tan (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
          Complex.tan (z * (q : ℂ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k))
      Filter.atTop (nhds (Complex.sin z / z)) :=
  (qTrigSincProd_hasProd_complex hq hz hcos hsin).tendsto_prod_nat

/-- Exponential-trigonometric infinite product formula for `Complex.sin z / z` with integer base
`2 < q` (as `HasProd`). -/
theorem qTrigSincProd_int_hasProd_complex {q : ℤ} (hq : 2 < q) {z : ℂ} (hz : z ≠ 0)
    (hcos : ∀ k : ℕ, Complex.cos (z * (q : ℂ) ^ (-(k : ℤ))) ≠ 0)
    (hsin : ∀ k : ℕ, Complex.sin (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ≠ 0) :
    HasProd
      (fun k : ℕ ↦
        (q : ℂ) ^ (-((q : ℤ) ^ k * ((k : ℤ) * (q - 1) + q))) *
          z ^ ((q - 1) * (q : ℤ) ^ k) *
          Complex.cos (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
          Complex.cos (z * (q : ℂ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k) *
          Complex.tan (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
          Complex.tan (z * (q : ℂ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k))
      (Complex.sin z / z) :=
  qTrigSincProd_hasProd_complex (le_of_lt hq) hz hcos hsin

/-- Exponential-trigonometric infinite product formula for `Complex.sin z / z` with integer base
`2 < q` (as `∏'`). -/
theorem qTrigSincProd_int_complex {q : ℤ} (hq : 2 < q) {z : ℂ} (hz : z ≠ 0)
    (hcos : ∀ k : ℕ, Complex.cos (z * (q : ℂ) ^ (-(k : ℤ))) ≠ 0)
    (hsin : ∀ k : ℕ, Complex.sin (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ≠ 0) :
    ∏' k : ℕ,
      (q : ℂ) ^ (-((q : ℤ) ^ k * ((k : ℤ) * (q - 1) + q))) *
        z ^ ((q - 1) * (q : ℤ) ^ k) *
        Complex.cos (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
        Complex.cos (z * (q : ℂ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k) *
        Complex.tan (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
        Complex.tan (z * (q : ℂ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k) =
      Complex.sin z / z :=
  (qTrigSincProd_int_hasProd_complex hq hz hcos hsin).tprod_eq

/-- Exponential-trigonometric infinite product formula for `Real.sin x / x` with integer base
`2 ≤ q` (as `HasProd`). -/
theorem qTrigSincProd_hasProd_real {q : ℤ} (hq : 2 ≤ q) {x : ℝ} (hx : x ≠ 0)
    (hcos : ∀ k : ℕ, Real.cos (x * (q : ℝ) ^ (-(k : ℤ))) ≠ 0)
    (hsin : ∀ k : ℕ, Real.sin (x * (q : ℝ) ^ (-(k : ℤ) - 1)) ≠ 0) :
    HasProd
      (fun k : ℕ ↦
        (q : ℝ) ^ (-((q : ℤ) ^ k * ((k : ℤ) * (q - 1) + q))) *
          x ^ ((q - 1) * (q : ℤ) ^ k) *
          Real.cos (x * (q : ℝ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
          Real.cos (x * (q : ℝ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k) *
          Real.tan (x * (q : ℝ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
          Real.tan (x * (q : ℝ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k))
      (Real.sin x / x) := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hcosC : ∀ k : ℕ, Complex.cos ((x : ℂ) * (q : ℂ) ^ (-(k : ℤ))) ≠ 0 := by
    intro k
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_zpow, ← Complex.ofReal_mul,
      ← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr (hcos k)
  have hsinC : ∀ k : ℕ, Complex.sin ((x : ℂ) * (q : ℂ) ^ (-(k : ℤ) - 1)) ≠ 0 := by
    intro k
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_zpow, ← Complex.ofReal_mul,
      ← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr (hsin k)
  refine hasProd_real_of_complex ?_
  have hc := qTrigSincProd_hasProd_complex hq hxC hcosC hsinC
  have hlim : (Complex.sin (x : ℂ) / (x : ℂ)) = ((Real.sin x / x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, ← Complex.ofReal_div]
  rw [hlim] at hc
  refine hc.congr_fun fun k ↦ ?_
  simp only [← Complex.ofReal_intCast, ← Complex.ofReal_zpow, ← Complex.ofReal_cos,
    ← complex_ofReal_tan, ← Complex.ofReal_mul]

/-- Exponential-trigonometric infinite product formula for `Real.sin x / x` with integer base
`2 ≤ q` (as `∏'`). -/
theorem qTrigSincProd_real {q : ℤ} (hq : 2 ≤ q) {x : ℝ} (hx : x ≠ 0)
    (hcos : ∀ k : ℕ, Real.cos (x * (q : ℝ) ^ (-(k : ℤ))) ≠ 0)
    (hsin : ∀ k : ℕ, Real.sin (x * (q : ℝ) ^ (-(k : ℤ) - 1)) ≠ 0) :
    ∏' k : ℕ,
      (q : ℝ) ^ (-((q : ℤ) ^ k * ((k : ℤ) * (q - 1) + q))) *
        x ^ ((q - 1) * (q : ℤ) ^ k) *
        Real.cos (x * (q : ℝ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
        Real.cos (x * (q : ℝ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k) *
        Real.tan (x * (q : ℝ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
        Real.tan (x * (q : ℝ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k) =
      Real.sin x / x :=
  (qTrigSincProd_hasProd_real hq hx hcos hsin).tprod_eq

/-- Partial-product convergence for the exponential-trigonometric product for `Real.sin x / x`
with integer base `2 ≤ q`. -/
theorem tendsto_prod_range_qTrigSincProd_real {q : ℤ} (hq : 2 ≤ q) {x : ℝ} (hx : x ≠ 0)
    (hcos : ∀ k : ℕ, Real.cos (x * (q : ℝ) ^ (-(k : ℤ))) ≠ 0)
    (hsin : ∀ k : ℕ, Real.sin (x * (q : ℝ) ^ (-(k : ℤ) - 1)) ≠ 0) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∏ k ∈ Finset.range N,
        (q : ℝ) ^ (-((q : ℤ) ^ k * ((k : ℤ) * (q - 1) + q))) *
          x ^ ((q - 1) * (q : ℤ) ^ k) *
          Real.cos (x * (q : ℝ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
          Real.cos (x * (q : ℝ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k) *
          Real.tan (x * (q : ℝ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
          Real.tan (x * (q : ℝ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k))
      Filter.atTop (nhds (Real.sin x / x)) :=
  (qTrigSincProd_hasProd_real hq hx hcos hsin).tendsto_prod_nat

/-- Exponential-trigonometric infinite product formula for `Real.sin x / x` with integer base
`2 < q` (as `HasProd`). -/
theorem qTrigSincProd_int_hasProd_real {q : ℤ} (hq : 2 < q) {x : ℝ} (hx : x ≠ 0)
    (hcos : ∀ k : ℕ, Real.cos (x * (q : ℝ) ^ (-(k : ℤ))) ≠ 0)
    (hsin : ∀ k : ℕ, Real.sin (x * (q : ℝ) ^ (-(k : ℤ) - 1)) ≠ 0) :
    HasProd
      (fun k : ℕ ↦
        (q : ℝ) ^ (-((q : ℤ) ^ k * ((k : ℤ) * (q - 1) + q))) *
          x ^ ((q - 1) * (q : ℤ) ^ k) *
          Real.cos (x * (q : ℝ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
          Real.cos (x * (q : ℝ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k) *
          Real.tan (x * (q : ℝ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
          Real.tan (x * (q : ℝ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k))
      (Real.sin x / x) :=
  qTrigSincProd_hasProd_real (le_of_lt hq) hx hcos hsin

/-- Exponential-trigonometric infinite product formula for `Real.sin x / x` with integer base
`2 < q` (as `∏'`). -/
theorem qTrigSincProd_int_real {q : ℤ} (hq : 2 < q) {x : ℝ} (hx : x ≠ 0)
    (hcos : ∀ k : ℕ, Real.cos (x * (q : ℝ) ^ (-(k : ℤ))) ≠ 0)
    (hsin : ∀ k : ℕ, Real.sin (x * (q : ℝ) ^ (-(k : ℤ) - 1)) ≠ 0) :
    ∏' k : ℕ,
      (q : ℝ) ^ (-((q : ℤ) ^ k * ((k : ℤ) * (q - 1) + q))) *
        x ^ ((q - 1) * (q : ℤ) ^ k) *
        Real.cos (x * (q : ℝ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
        Real.cos (x * (q : ℝ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k) *
        Real.tan (x * (q : ℝ) ^ (-(k : ℤ) - 1)) ^ (-((q : ℤ) ^ (k + 1))) *
        Real.tan (x * (q : ℝ) ^ (-(k : ℤ))) ^ ((q : ℤ) ^ k) =
      Real.sin x / x :=
  (qTrigSincProd_int_hasProd_real hq hx hcos hsin).tprod_eq

/-! ### Section 3, Example 2 / Equation (15): Base-3 Specialization -/

/-- Base-3 specialization of the exponential-trigonometric infinite product for `Complex.sin z / z`
(as `HasProd`). -/
theorem qTrigSincProd_three_hasProd_complex {z : ℂ} (hz : z ≠ 0)
    (hcos : ∀ k : ℕ, Complex.cos ((3 : ℂ) ^ (-(k : ℤ)) * z) ≠ 0)
    (hsin : ∀ k : ℕ, Complex.sin ((3 : ℂ) ^ (-(k : ℤ) - 1) * z) ≠ 0) :
    HasProd
      (fun k : ℕ ↦
        (3 : ℂ) ^ (-((3 : ℤ) ^ k * (2 * (k : ℤ) + 3))) * z ^ (2 * (3 : ℤ) ^ k) *
          Complex.cos ((3 : ℂ) ^ (-(k : ℤ) - 1) * z) ^ (-((3 : ℤ) ^ (k + 1))) *
          Complex.cos ((3 : ℂ) ^ (-(k : ℤ)) * z) ^ ((3 : ℤ) ^ k) *
          Complex.tan ((3 : ℂ) ^ (-(k : ℤ) - 1) * z) ^ (-((3 : ℤ) ^ (k + 1))) *
          Complex.tan ((3 : ℂ) ^ (-(k : ℤ)) * z) ^ ((3 : ℤ) ^ k))
      (Complex.sin z / z) := by
  have hcos' : ∀ k : ℕ, Complex.cos (z * ((3 : ℤ) : ℂ) ^ (-(k : ℤ))) ≠ 0 := by
    intro k
    simpa [mul_comm] using hcos k
  have hsin' : ∀ k : ℕ, Complex.sin (z * ((3 : ℤ) : ℂ) ^ (-(k : ℤ) - 1)) ≠ 0 := by
    intro k
    simpa [mul_comm] using hsin k
  have h := qTrigSincProd_hasProd_complex (q := 3) (by omega) hz hcos' hsin'
  refine h.congr_fun fun k ↦ ?_
  have hexp1 : (k : ℤ) * ((3 : ℤ) - 1) + 3 = 2 * (k : ℤ) + 3 := by ring
  have hexp2 : ((3 : ℤ) - 1) * (3 : ℤ) ^ k = 2 * (3 : ℤ) ^ k := by ring
  simp only [Int.cast_ofNat, hexp1, hexp2, mul_comm z]

/-- Base-3 specialization of the exponential-trigonometric infinite product for `Complex.sin z / z`
(as `∏'`). -/
theorem qTrigSincProd_three_complex {z : ℂ} (hz : z ≠ 0)
    (hcos : ∀ k : ℕ, Complex.cos ((3 : ℂ) ^ (-(k : ℤ)) * z) ≠ 0)
    (hsin : ∀ k : ℕ, Complex.sin ((3 : ℂ) ^ (-(k : ℤ) - 1) * z) ≠ 0) :
    ∏' k : ℕ,
      (3 : ℂ) ^ (-((3 : ℤ) ^ k * (2 * (k : ℤ) + 3))) * z ^ (2 * (3 : ℤ) ^ k) *
        Complex.cos ((3 : ℂ) ^ (-(k : ℤ) - 1) * z) ^ (-((3 : ℤ) ^ (k + 1))) *
        Complex.cos ((3 : ℂ) ^ (-(k : ℤ)) * z) ^ ((3 : ℤ) ^ k) *
        Complex.tan ((3 : ℂ) ^ (-(k : ℤ) - 1) * z) ^ (-((3 : ℤ) ^ (k + 1))) *
        Complex.tan ((3 : ℂ) ^ (-(k : ℤ)) * z) ^ ((3 : ℤ) ^ k) =
      Complex.sin z / z :=
  (qTrigSincProd_three_hasProd_complex hz hcos hsin).tprod_eq

/-- Base-3 specialization of the exponential-trigonometric infinite product for `Real.sin x / x`
(as `HasProd`). -/
theorem qTrigSincProd_three_hasProd_real {x : ℝ} (hx : x ≠ 0)
    (hcos : ∀ k : ℕ, Real.cos ((3 : ℝ) ^ (-(k : ℤ)) * x) ≠ 0)
    (hsin : ∀ k : ℕ, Real.sin ((3 : ℝ) ^ (-(k : ℤ) - 1) * x) ≠ 0) :
    HasProd
      (fun k : ℕ ↦
        (3 : ℝ) ^ (-((3 : ℤ) ^ k * (2 * (k : ℤ) + 3))) * x ^ (2 * (3 : ℤ) ^ k) *
          Real.cos ((3 : ℝ) ^ (-(k : ℤ) - 1) * x) ^ (-((3 : ℤ) ^ (k + 1))) *
          Real.cos ((3 : ℝ) ^ (-(k : ℤ)) * x) ^ ((3 : ℤ) ^ k) *
          Real.tan ((3 : ℝ) ^ (-(k : ℤ) - 1) * x) ^ (-((3 : ℤ) ^ (k + 1))) *
          Real.tan ((3 : ℝ) ^ (-(k : ℤ)) * x) ^ ((3 : ℤ) ^ k))
      (Real.sin x / x) := by
  have hcos' : ∀ k : ℕ, Real.cos (x * ((3 : ℤ) : ℝ) ^ (-(k : ℤ))) ≠ 0 := by
    intro k
    simpa [mul_comm] using hcos k
  have hsin' : ∀ k : ℕ, Real.sin (x * ((3 : ℤ) : ℝ) ^ (-(k : ℤ) - 1)) ≠ 0 := by
    intro k
    simpa [mul_comm] using hsin k
  have h := qTrigSincProd_hasProd_real (q := 3) (by omega) hx hcos' hsin'
  refine h.congr_fun fun k ↦ ?_
  have hexp1 : (k : ℤ) * ((3 : ℤ) - 1) + 3 = 2 * (k : ℤ) + 3 := by ring
  have hexp2 : ((3 : ℤ) - 1) * (3 : ℤ) ^ k = 2 * (3 : ℤ) ^ k := by ring
  simp only [Int.cast_ofNat, hexp1, hexp2, mul_comm x]

/-- Base-3 specialization of the exponential-trigonometric infinite product for `Real.sin x / x`
(as `∏'`). -/
theorem qTrigSincProd_three_real {x : ℝ} (hx : x ≠ 0)
    (hcos : ∀ k : ℕ, Real.cos ((3 : ℝ) ^ (-(k : ℤ)) * x) ≠ 0)
    (hsin : ∀ k : ℕ, Real.sin ((3 : ℝ) ^ (-(k : ℤ) - 1) * x) ≠ 0) :
    ∏' k : ℕ,
      (3 : ℝ) ^ (-((3 : ℤ) ^ k * (2 * (k : ℤ) + 3))) * x ^ (2 * (3 : ℤ) ^ k) *
        Real.cos ((3 : ℝ) ^ (-(k : ℤ) - 1) * x) ^ (-((3 : ℤ) ^ (k + 1))) *
        Real.cos ((3 : ℝ) ^ (-(k : ℤ)) * x) ^ ((3 : ℤ) ^ k) *
        Real.tan ((3 : ℝ) ^ (-(k : ℤ) - 1) * x) ^ (-((3 : ℤ) ^ (k + 1))) *
        Real.tan ((3 : ℝ) ^ (-(k : ℤ)) * x) ^ ((3 : ℤ) ^ k) =
      Real.sin x / x :=
  (qTrigSincProd_three_hasProd_real hx hcos hsin).tprod_eq

/-! ### Section 3, Equation (9): Telescoping `q`-Sine-Cosecant Infinite Product -/

/-- Telescoping $q$-sine-cosecant infinite product formula for `Complex.sin z / z` with integer
base `2 ≤ q` (as `HasProd`). -/
theorem qSinCscSincProd_hasProd_complex {q : ℤ} (hq : 2 ≤ q) {z : ℂ} (hz : z ≠ 0)
    (hsin : ∀ k : ℕ, Complex.sin (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ≠ 0) :
    HasProd
      (fun k : ℕ ↦
        Complex.sin (z * (q : ℂ) ^ (-(k : ℤ))) *
          (Complex.sin (z * (q : ℂ) ^ (-(k : ℤ) - 1)))⁻¹ / (q : ℂ))
      (Complex.sin z / z) := by
  have hqC : (q : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  let G : ℕ → ℂ := fun k ↦
    ((q : ℂ) ^ (k : ℤ) * Complex.sin (z * (q : ℂ) ^ (-(k : ℤ)))) / z
  have hG0 : G 0 = Complex.sin z / z := by
    simp [G]
  have hG_ne : ∀ k : ℕ, G (k + 1) ≠ 0 := by
    intro k
    have hsin_k : Complex.sin (z * (q : ℂ) ^ (-((k + 1 : ℕ) : ℤ))) ≠ 0 := by
      have hexp : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by omega
      rw [hexp]
      exact hsin k
    exact div_ne_zero (mul_ne_zero (zpow_ne_zero _ hqC) hsin_k) hz
  have hterm : ∀ k : ℕ,
      Complex.sin (z * (q : ℂ) ^ (-(k : ℤ))) *
          (Complex.sin (z * (q : ℂ) ^ (-(k : ℤ) - 1)))⁻¹ / (q : ℂ) =
        G k / G (k + 1) := by
    intro k
    have hexp2 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
    have hexp3 : -((k : ℤ) + 1) = -(k : ℤ) - 1 := by ring
    simp only [G, hexp2, zpow_add_one₀ hqC]
    rw [hexp3]
    field_simp [hqC, hz]
  simp_rw [hterm]
  rw [← hG0]
  have hG_sinc : ∀ k : ℕ, G k = Complex.sinc (z * (q : ℂ) ^ (-(k : ℤ))) := by
    intro k
    let w : ℂ := z * (q : ℂ) ^ (-(k : ℤ))
    have hw_ne : w ≠ 0 := mul_ne_zero hz (zpow_ne_zero _ hqC)
    rw [Complex.sinc_of_ne_zero hw_ne]
    simp only [G, w, zpow_neg, zpow_natCast]
    field_simp [hz, pow_ne_zero k hqC]
  have hqR_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_const_mul_zpow_neg_nat_zero hq ‖z‖).eventually_le_const zero_lt_one)
  refine hasProd_div_succ_of_norm_sub_one_le hG_ne (C := ‖z‖ ^ 2) (r := 1 / 4)
    (by norm_num) (by norm_num) ⟨K, fun k hk ↦ ?_⟩
  let w : ℂ := z * (q : ℂ) ^ (-(k : ℤ))
  have hw_norm : ‖w‖ = ‖z‖ * (q : ℝ) ^ (-(k : ℤ)) := by
    simp [w, abs_of_pos hqR_pos]
  have hw_le_one : ‖w‖ ≤ 1 := hw_norm ▸ hK k hk
  have hsinc_sub : ‖G k - 1‖ ≤ ‖w‖ ^ 2 := by
    rw [hG_sinc k]
    exact norm_sinc_sub_one_le hw_le_one
  have hpow_quarter : ((q : ℝ) ^ (-(k : ℤ))) ^ 2 ≤ (1 / 4 : ℝ) ^ k := by
    rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm k 2, pow_mul, one_div, inv_pow]
    have hq_sq : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
      have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
      nlinarith
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hq_sq k)
  calc
    ‖G k - 1‖
      ≤ ‖w‖ ^ 2 := hsinc_sub
    _ = ‖z‖ ^ 2 * ((q : ℝ) ^ (-(k : ℤ))) ^ 2 := by rw [hw_norm, mul_pow]
    _ ≤ ‖z‖ ^ 2 * (1 / 4 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left hpow_quarter (sq_nonneg _)

/-- Telescoping $q$-sine-cosecant infinite product formula for `Complex.sin z / z` with integer
base `2 ≤ q` (as `∏'`). -/
theorem qSinCscSincProd_complex {q : ℤ} (hq : 2 ≤ q) {z : ℂ} (hz : z ≠ 0)
    (hsin : ∀ k : ℕ, Complex.sin (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ≠ 0) :
    ∏' k : ℕ,
      Complex.sin (z * (q : ℂ) ^ (-(k : ℤ))) *
        (Complex.sin (z * (q : ℂ) ^ (-(k : ℤ) - 1)))⁻¹ / (q : ℂ) =
      Complex.sin z / z :=
  (qSinCscSincProd_hasProd_complex hq hz hsin).tprod_eq

/-- Partial-product convergence for the telescoping $q$-sine-cosecant product for
`Complex.sin z / z` with integer base `2 ≤ q`. -/
theorem tendsto_prod_range_qSinCscSincProd_complex {q : ℤ} (hq : 2 ≤ q) {z : ℂ} (hz : z ≠ 0)
    (hsin : ∀ k : ℕ, Complex.sin (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ≠ 0) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∏ k ∈ Finset.range N,
        Complex.sin (z * (q : ℂ) ^ (-(k : ℤ))) *
          (Complex.sin (z * (q : ℂ) ^ (-(k : ℤ) - 1)))⁻¹ / (q : ℂ))
      Filter.atTop (nhds (Complex.sin z / z)) :=
  (qSinCscSincProd_hasProd_complex hq hz hsin).tendsto_prod_nat

/-- Telescoping $q$-sine-cosecant infinite product formula for `Complex.sin z / z` with integer
base `2 < q` (as `HasProd`). -/
theorem qSinCscSincProd_int_hasProd_complex {q : ℤ} (hq : 2 < q) {z : ℂ} (hz : z ≠ 0)
    (hsin : ∀ k : ℕ, Complex.sin (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ≠ 0) :
    HasProd
      (fun k : ℕ ↦
        Complex.sin (z * (q : ℂ) ^ (-(k : ℤ))) *
          (Complex.sin (z * (q : ℂ) ^ (-(k : ℤ) - 1)))⁻¹ / (q : ℂ))
      (Complex.sin z / z) :=
  qSinCscSincProd_hasProd_complex (le_of_lt hq) hz hsin

/-- Telescoping $q$-sine-cosecant infinite product formula for `Complex.sin z / z` with integer
base `2 < q` (as `∏'`). -/
theorem qSinCscSincProd_int_complex {q : ℤ} (hq : 2 < q) {z : ℂ} (hz : z ≠ 0)
    (hsin : ∀ k : ℕ, Complex.sin (z * (q : ℂ) ^ (-(k : ℤ) - 1)) ≠ 0) :
    ∏' k : ℕ,
      Complex.sin (z * (q : ℂ) ^ (-(k : ℤ))) *
        (Complex.sin (z * (q : ℂ) ^ (-(k : ℤ) - 1)))⁻¹ / (q : ℂ) =
      Complex.sin z / z :=
  (qSinCscSincProd_int_hasProd_complex hq hz hsin).tprod_eq

/-- Telescoping $q$-sine-cosecant infinite product formula for `Real.sin x / x` with integer
base `2 ≤ q` (as `HasProd`). -/
theorem qSinCscSincProd_hasProd_real {q : ℤ} (hq : 2 ≤ q) {x : ℝ} (hx : x ≠ 0)
    (hsin : ∀ k : ℕ, Real.sin (x * (q : ℝ) ^ (-(k : ℤ) - 1)) ≠ 0) :
    HasProd
      (fun k : ℕ ↦
        Real.sin (x * (q : ℝ) ^ (-(k : ℤ))) *
          (Real.sin (x * (q : ℝ) ^ (-(k : ℤ) - 1)))⁻¹ / (q : ℝ))
      (Real.sin x / x) := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hsinC : ∀ k : ℕ, Complex.sin ((x : ℂ) * (q : ℂ) ^ (-(k : ℤ) - 1)) ≠ 0 := by
    intro k
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_zpow, ← Complex.ofReal_mul,
      ← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr (hsin k)
  refine hasProd_real_of_complex ?_
  have hc := qSinCscSincProd_hasProd_complex hq hxC hsinC
  have hlim : (Complex.sin (x : ℂ) / (x : ℂ)) = ((Real.sin x / x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, ← Complex.ofReal_div]
  rw [hlim] at hc
  refine hc.congr_fun fun k ↦ ?_
  simp only [← Complex.ofReal_intCast, ← Complex.ofReal_zpow, ← Complex.ofReal_sin,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_div]

/-- Telescoping $q$-sine-cosecant infinite product formula for `Real.sin x / x` with integer
base `2 ≤ q` (as `∏'`). -/
theorem qSinCscSincProd_real {q : ℤ} (hq : 2 ≤ q) {x : ℝ} (hx : x ≠ 0)
    (hsin : ∀ k : ℕ, Real.sin (x * (q : ℝ) ^ (-(k : ℤ) - 1)) ≠ 0) :
    ∏' k : ℕ,
      Real.sin (x * (q : ℝ) ^ (-(k : ℤ))) *
        (Real.sin (x * (q : ℝ) ^ (-(k : ℤ) - 1)))⁻¹ / (q : ℝ) =
      Real.sin x / x :=
  (qSinCscSincProd_hasProd_real hq hx hsin).tprod_eq

/-- Partial-product convergence for the telescoping $q$-sine-cosecant product for `Real.sin x / x`
with integer base `2 ≤ q`. -/
theorem tendsto_prod_range_qSinCscSincProd_real {q : ℤ} (hq : 2 ≤ q) {x : ℝ} (hx : x ≠ 0)
    (hsin : ∀ k : ℕ, Real.sin (x * (q : ℝ) ^ (-(k : ℤ) - 1)) ≠ 0) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∏ k ∈ Finset.range N,
        Real.sin (x * (q : ℝ) ^ (-(k : ℤ))) *
          (Real.sin (x * (q : ℝ) ^ (-(k : ℤ) - 1)))⁻¹ / (q : ℝ))
      Filter.atTop (nhds (Real.sin x / x)) :=
  (qSinCscSincProd_hasProd_real hq hx hsin).tendsto_prod_nat

/-- Telescoping $q$-sine-cosecant infinite product formula for `Real.sin x / x` with integer
base `2 < q` (as `HasProd`). -/
theorem qSinCscSincProd_int_hasProd_real {q : ℤ} (hq : 2 < q) {x : ℝ} (hx : x ≠ 0)
    (hsin : ∀ k : ℕ, Real.sin (x * (q : ℝ) ^ (-(k : ℤ) - 1)) ≠ 0) :
    HasProd
      (fun k : ℕ ↦
        Real.sin (x * (q : ℝ) ^ (-(k : ℤ))) *
          (Real.sin (x * (q : ℝ) ^ (-(k : ℤ) - 1)))⁻¹ / (q : ℝ))
      (Real.sin x / x) :=
  qSinCscSincProd_hasProd_real (le_of_lt hq) hx hsin

/-- Telescoping $q$-sine-cosecant infinite product formula for `Real.sin x / x` with integer
base `2 < q` (as `∏'`). -/
theorem qSinCscSincProd_int_real {q : ℤ} (hq : 2 < q) {x : ℝ} (hx : x ≠ 0)
    (hsin : ∀ k : ℕ, Real.sin (x * (q : ℝ) ^ (-(k : ℤ) - 1)) ≠ 0) :
    ∏' k : ℕ,
      Real.sin (x * (q : ℝ) ^ (-(k : ℤ))) *
        (Real.sin (x * (q : ℝ) ^ (-(k : ℤ) - 1)))⁻¹ / (q : ℝ) =
      Real.sin x / x :=
  (qSinCscSincProd_int_hasProd_real hq hx hsin).tprod_eq

/-! ### Section 3, Equation (10): Finite Cosine-Sum Infinite Product -/

private lemma two_mul_sin_mul_sum_cos_Icc (q : ℕ) (w : ℂ) :
    2 * Complex.sin w *
        (∑ n ∈ Finset.Icc 1 q, Complex.cos ((2 * (n : ℂ) - 1) * w)) =
      Complex.sin (2 * (q : ℂ) * w) := by
  have hsum :
      ∑ n ∈ Finset.Icc 1 q, Complex.cos ((2 * (n : ℂ) - 1) * w) =
        ∑ i ∈ Finset.range q, Complex.cos (2 * w * (i : ℂ) + w) := by
    refine (Finset.sum_bij (fun (i : ℕ) _ ↦ i + 1) ?_ ?_ ?_ ?_).symm
    · intro i hi
      rw [Finset.mem_range] at hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ hab
      omega
    · intro n hn
      rw [Finset.mem_Icc] at hn
      exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _
      congr 1
      push_cast
      ring
  have htrig := Complex.sin_mul_sum_cos q (2 * w) w
  have harg1 : 2 * w / 2 = w := mul_div_cancel_left₀ w two_ne_zero
  have harg2 : (q : ℂ) * (2 * w) / 2 = (q : ℂ) * w := by ring
  have harg3 : ((q : ℂ) - 1) * (2 * w) / 2 + w = (q : ℂ) * w := by ring
  rw [harg1, harg2, harg3] at htrig
  calc
    2 * Complex.sin w * ∑ n ∈ Finset.Icc 1 q, Complex.cos ((2 * (n : ℂ) - 1) * w)
      = 2 * (Complex.sin w * ∑ i ∈ Finset.range q, Complex.cos (2 * w * (i : ℂ) + w)) := by
          rw [hsum]
          ring
    _ = 2 * Complex.sin ((q : ℂ) * w) * Complex.cos ((q : ℂ) * w) := by
          rw [htrig]
          ring
    _ = Complex.sin (2 * ((q : ℂ) * w)) := (Complex.sin_two_mul ((q : ℂ) * w)).symm
    _ = Complex.sin (2 * (q : ℂ) * w) := by ring_nf

private lemma sin_mul_prod_range_qCosSum {q : ℕ} (hq : 1 ≤ q) (N : ℕ) (z : ℂ) :
    Complex.sin (z / (2 * (q : ℂ)) ^ N) *
        ((2 * (q : ℂ)) ^ N * ∏ k ∈ Finset.range N,
          (∑ n ∈ Finset.Icc 1 q,
            Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (k + 1))) / (q : ℂ)) =
      Complex.sin z := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, pow_succ]
    let w : ℂ := z / (2 * (q : ℂ)) ^ (N + 1)
    have hstep :
        2 * (q : ℂ) * Complex.sin w *
            ((∑ n ∈ Finset.Icc 1 q,
              Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (N + 1))) / (q : ℂ)) =
          Complex.sin (z / (2 * (q : ℂ)) ^ N) := by
      have hcos_eq :
          ∑ n ∈ Finset.Icc 1 q,
              Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (N + 1)) =
            ∑ n ∈ Finset.Icc 1 q, Complex.cos ((2 * (n : ℂ) - 1) * w) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp only [w]
        ring_nf
      have h2qw : 2 * (q : ℂ) * w = z / (2 * (q : ℂ)) ^ N := by
        simp only [w, pow_succ]
        field_simp [hqC]
      calc
        2 * (q : ℂ) * Complex.sin w *
            ((∑ n ∈ Finset.Icc 1 q,
              Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (N + 1))) / (q : ℂ))
          = (2 * Complex.sin w *
              ∑ n ∈ Finset.Icc 1 q, Complex.cos ((2 * (n : ℂ) - 1) * w)) *
              ((q : ℂ) / (q : ℂ)) := by
              rw [hcos_eq]
              ring
        _ = Complex.sin (2 * (q : ℂ) * w) * 1 := by
              rw [two_mul_sin_mul_sum_cos_Icc, div_self hqC]
        _ = Complex.sin (z / (2 * (q : ℂ)) ^ N) := by rw [mul_one, h2qw]
    calc
      Complex.sin (z / (2 * (q : ℂ)) ^ (N + 1)) *
          ((2 * (q : ℂ)) ^ N * (2 * (q : ℂ)) *
            ((∏ k ∈ Finset.range N,
              (∑ n ∈ Finset.Icc 1 q,
                Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (k + 1))) / (q : ℂ)) *
              ((∑ n ∈ Finset.Icc 1 q,
                Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (N + 1))) / (q : ℂ))))
        = (2 * (q : ℂ) * Complex.sin w *
              ((∑ n ∈ Finset.Icc 1 q,
                Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (N + 1))) / (q : ℂ))) *
            ((2 * (q : ℂ)) ^ N * ∏ k ∈ Finset.range N,
              (∑ n ∈ Finset.Icc 1 q,
                Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (k + 1))) / (q : ℂ)) := by
            simp only [w]
            ring
      _ = Complex.sin (z / (2 * (q : ℂ)) ^ N) *
            ((2 * (q : ℂ)) ^ N * ∏ k ∈ Finset.range N,
              (∑ n ∈ Finset.Icc 1 q,
                Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (k + 1))) / (q : ℂ)) := by
            rw [hstep]
      _ = Complex.sin z := ih

private lemma norm_cos_sub_one_le {v : ℂ} (hv : ‖v‖ ≤ 2) :
    ‖Complex.cos v - 1‖ ≤ 2 * ‖v‖ ^ 2 := by
  have hcos : Complex.cos v - 1 = -2 * Complex.sin (v / 2) ^ 2 := by
    have h := Complex.cos_two_mul (v / 2)
    rw [show 2 * (v / 2) = v by ring] at h
    have hsq := Complex.cos_sq_add_sin_sq (v / 2)
    linear_combination h + 2 * hsq
  have hv2 : ‖v / 2‖ ≤ 1 := by
    rw [norm_div, Complex.norm_ofNat]
    linarith
  have hsinc_le : ‖Complex.sinc (v / 2)‖ ≤ 2 := by
    have h := norm_sinc_sub_one_le hv2
    have h1 : ‖Complex.sinc (v / 2)‖ - ‖(1 : ℂ)‖ ≤ ‖Complex.sinc (v / 2) - 1‖ :=
      norm_sub_norm_le _ _
    have h2 : ‖v / 2‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (v / 2)]
    rw [norm_one] at h1
    linarith
  have hsin_le : ‖Complex.sin (v / 2)‖ ≤ ‖v‖ := by
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hv2_ne : v / 2 ≠ 0 := div_ne_zero hv0 two_ne_zero
      have hsin_eq : Complex.sin (v / 2) = (v / 2) * Complex.sinc (v / 2) := by
        rw [Complex.sinc_of_ne_zero hv2_ne, mul_div_cancel₀ _ hv2_ne]
      rw [hsin_eq, norm_mul, norm_div, Complex.norm_ofNat]
      calc
        (‖v‖ / 2) * ‖Complex.sinc (v / 2)‖
          ≤ (‖v‖ / 2) * 2 := mul_le_mul_of_nonneg_left hsinc_le (by positivity)
        _ = ‖v‖ := by ring
  rw [hcos, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsin_le 2) (by norm_num)

private lemma multipliable_qCosSum_complex {q : ℕ} (hq : 1 ≤ q) (z : ℂ) :
    Multipliable (fun k : ℕ ↦
      (∑ n ∈ Finset.Icc 1 q,
        Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (k + 1))) / (q : ℂ)) := by
  let c : ℕ → ℂ := fun k ↦
    (∑ n ∈ Finset.Icc 1 q,
      Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (k + 1))) / (q : ℂ)
  refine (Complex.multipliable_one_add_of_summable
    (Summable.of_norm (f := fun k ↦ c k - 1) ?_)).congr fun k ↦ ?_
  swap
  · dsimp [c]
    ring
  have hqR_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hqC_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2_tend : Filter.Tendsto (fun k : ℕ ↦ ‖z‖ * (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  obtain ⟨K, hK⟩ := eventually_atTop.mp (h2_tend.eventually_le_const (by norm_num : (0 : ℝ) < 2))
  have hgeom : Summable (fun k : ℕ ↦ 2 * ‖z‖ ^ 2 * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  rw [← summable_nat_add_iff K]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_nat_add_iff K).mpr hgeom)
  let m : ℕ := k + K
  have hm_le : ‖z‖ * (1 / 2 : ℝ) ^ m ≤ 2 := hK m (by omega)
  have hsub_eq :
      c m - 1 =
        (∑ n ∈ Finset.Icc 1 q,
          (Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (m + 1)) - 1)) / (q : ℂ) := by
    have hcard : (Finset.Icc 1 q).card = q := by simp
    simp only [c, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    rw [sub_div, div_self hqC_ne]
  rw [hsub_eq, norm_div, Complex.norm_natCast]
  have hterm_bound : ∀ n ∈ Finset.Icc 1 q,
      ‖Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (m + 1)) - 1‖ ≤
        2 * ‖z‖ ^ 2 * (1 / 4 : ℝ) ^ m := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    let v : ℂ := (2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (m + 1)
    have hv_norm : ‖v‖ ≤ ‖z‖ * (1 / 2 : ℝ) ^ m := by
      have hcoeff : ‖2 * (n : ℂ) - 1‖ ≤ 2 * (q : ℝ) := by
        have hcast : (2 * (n : ℂ) - 1) = ((2 * (n : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
          linarith)]
        have : (n : ℝ) ≤ q := by exact_mod_cast hn.2
        linarith
      have hpow2q : (2 : ℝ) ^ m ≤ (2 * (q : ℝ)) ^ m := by
        refine pow_le_pow_left₀ (by norm_num) ?_ m
        have : (1 : ℝ) ≤ q := by exact_mod_cast hq
        linarith
      rw [norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_natCast,
        pow_succ']
      calc
        ‖2 * (n : ℂ) - 1‖ * ‖z‖ / (2 * (q : ℝ) * (2 * (q : ℝ)) ^ m)
          ≤ (2 * (q : ℝ)) * ‖z‖ / (2 * (q : ℝ) * (2 * (q : ℝ)) ^ m) := by
              gcongr
        _ = ‖z‖ / (2 * (q : ℝ)) ^ m := by
              field_simp [hqR_pos.ne']
        _ ≤ ‖z‖ / (2 : ℝ) ^ m := by
              gcongr
        _ = ‖z‖ * (1 / 2 : ℝ) ^ m := by
              rw [div_eq_mul_inv, one_div, inv_pow]
    have hv_le2 : ‖v‖ ≤ 2 := le_trans hv_norm hm_le
    have hcos_v := norm_cos_sub_one_le hv_le2
    have hsq : ‖v‖ ^ 2 ≤ ‖z‖ ^ 2 * (1 / 4 : ℝ) ^ m := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hv_norm 2
      have h2 : (‖z‖ * (1 / 2 : ℝ) ^ m) ^ 2 = ‖z‖ ^ 2 * (1 / 4 : ℝ) ^ m := by
        rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
        norm_num
      linarith
    linarith
  have hsum_bound :
      ‖∑ n ∈ Finset.Icc 1 q,
          (Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (m + 1)) - 1)‖ ≤
        (q : ℝ) * (2 * ‖z‖ ^ 2 * (1 / 4 : ℝ) ^ m) := by
    calc
      ‖∑ n ∈ Finset.Icc 1 q,
          (Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (m + 1)) - 1)‖
        ≤ ∑ n ∈ Finset.Icc 1 q,
            ‖Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (m + 1)) - 1‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 q, (2 * ‖z‖ ^ 2 * (1 / 4 : ℝ) ^ m) :=
            Finset.sum_le_sum hterm_bound
      _ = (q : ℝ) * (2 * ‖z‖ ^ 2 * (1 / 4 : ℝ) ^ m) := by
            simp [nsmul_eq_mul]
  rw [div_le_iff₀ hqR_pos]
  linarith

private lemma tendsto_prod_range_qCosSum_complex_sinc {q : ℕ} (hq : 1 ≤ q) (z : ℂ) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∏ k ∈ Finset.range N,
        (∑ n ∈ Finset.Icc 1 q,
          Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (k + 1))) / (q : ℂ))
      Filter.atTop (nhds (Complex.sinc z)) := by
  classical
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hz : z = 0
  · subst hz
    have hcard : (Finset.Icc 1 q).card = q := by simp
    simp [hcard, div_self hqC]
  · rw [Complex.sinc_of_ne_zero hz]
    have h2q_norm : ‖(2 * (q : ℂ))⁻¹‖ < 1 := by
      rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
      have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
      rw [inv_lt_one_iff₀]
      exact Or.inr (by linarith)
    have htend_arg :
        Filter.Tendsto (fun N : ℕ ↦ z / (2 * (q : ℂ)) ^ N) Filter.atTop (nhds 0) := by
      simp_rw [div_eq_mul_inv, ← inv_pow]
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h2q_norm)
    have htend_sinc :
        Filter.Tendsto (fun N : ℕ ↦ Complex.sinc (z / (2 * (q : ℂ)) ^ N))
          Filter.atTop (nhds 1) := by
      have hc : Filter.Tendsto Complex.sinc (nhds 0) (nhds (Complex.sinc 0)) :=
        Complex.continuous_sinc.continuousAt
      rw [Complex.sinc_zero] at hc
      exact hc.comp htend_arg
    by_cases h_ne : ∀ N : ℕ, 1 ≤ N → Complex.sin (z / (2 * (q : ℂ)) ^ N) ≠ 0
    · have hlim :
          Filter.Tendsto
            (fun N : ℕ ↦ (Complex.sin z / z) * (Complex.sinc (z / (2 * (q : ℂ)) ^ N))⁻¹)
            Filter.atTop (nhds (Complex.sin z / z)) := by
        simpa using tendsto_const_nhds.mul (htend_sinc.inv₀ one_ne_zero)
      refine hlim.congr' ?_
      refine eventually_atTop.mpr ⟨1, fun N hN1 ↦ ?_⟩
      dsimp
      have hN : Complex.sin (z / (2 * (q : ℂ)) ^ N) ≠ 0 := h_ne N hN1
      have h2qN : (2 * (q : ℂ)) ^ N ≠ 0 := pow_ne_zero N (mul_ne_zero two_ne_zero hqC)
      have hzw : z / (2 * (q : ℂ)) ^ N ≠ 0 := div_ne_zero hz h2qN
      rw [Complex.sinc_of_ne_zero hzw, inv_div, ← sin_mul_prod_range_qCosSum hq N z]
      field_simp [hz, hN, h2qN]
    · push Not at h_ne
      obtain ⟨N₁, hN₁_pos, hsin_N₁⟩ := h_ne
      have hsin_z : Complex.sin z = 0 := by
        have h2qN₁ : (2 * (q : ℂ)) ^ N₁ ≠ 0 := pow_ne_zero N₁ (mul_ne_zero two_ne_zero hqC)
        have hz_eq : z = (((2 * q) ^ N₁ : ℕ) : ℂ) * (z / (2 * (q : ℂ)) ^ N₁) := by
          push_cast
          exact (mul_div_cancel₀ _ h2qN₁).symm
        rw [hz_eq]
        exact complex_sin_mul_nat_eq_zero hsin_N₁ ((2 * q) ^ N₁)
      rw [hsin_z, zero_div]
      have hev_ne : ∃ K : ℕ, ∀ M ≥ K, Complex.sin (z / (2 * (q : ℂ)) ^ M) ≠ 0 := by
        obtain ⟨K, hK⟩ := eventually_atTop.mp (htend_sinc.eventually_ne one_ne_zero)
        refine ⟨K, fun M hMK hsinM ↦ hK M hMK ?_⟩
        have h2qM : (2 * (q : ℂ)) ^ M ≠ 0 := pow_ne_zero M (mul_ne_zero two_ne_zero hqC)
        have hzw : z / (2 * (q : ℂ)) ^ M ≠ 0 := div_ne_zero hz h2qM
        rw [Complex.sinc_of_ne_zero hzw, hsinM, zero_div]
      let P : ℕ → Prop := fun N ↦ ∀ M ≥ N, Complex.sin (z / (2 * (q : ℂ)) ^ M) ≠ 0
      let M₀ : ℕ := Nat.find (p := P) hev_ne
      have hM₀_spec : P M₀ := Nat.find_spec (p := P) hev_ne
      have hN₁_lt_M₀ : N₁ < M₀ := by
        by_contra hle
        exact hM₀_spec N₁ (not_lt.mp hle) hsin_N₁
      obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, M₀ = m + 1 := ⟨M₀ - 1, by omega⟩
      have hm_lt : m < M₀ := by omega
      have hnot_Pm : ¬ P m := Nat.find_min (p := P) hev_ne hm_lt
      dsimp [P] at hnot_Pm
      push Not at hnot_Pm
      obtain ⟨r, hmr, hsin_r⟩ := hnot_Pm
      have hm_zero : Complex.sin (z / (2 * (q : ℂ)) ^ m) = 0 := by
        obtain rfl : r = m := by
          by_contra hne
          exact hM₀_spec r (by omega) hsin_r
        exact hsin_r
      have hm_succ_ne : Complex.sin (z / (2 * (q : ℂ)) ^ (m + 1)) ≠ 0 :=
        hM₀_spec (m + 1) (by omega)
      have hterm_zero :
          (∑ n ∈ Finset.Icc 1 q,
            Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (m + 1))) / (q : ℂ) = 0 := by
        let w : ℂ := z / (2 * (q : ℂ)) ^ (m + 1)
        have hcos_eq :
            ∑ n ∈ Finset.Icc 1 q,
                Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (m + 1)) =
              ∑ n ∈ Finset.Icc 1 q, Complex.cos ((2 * (n : ℂ) - 1) * w) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          simp only [w]
          ring_nf
        have h2qw : 2 * (q : ℂ) * w = z / (2 * (q : ℂ)) ^ m := by
          simp only [w, pow_succ]
          field_simp [hqC]
        have hprod0 :
            2 * Complex.sin w *
              ∑ n ∈ Finset.Icc 1 q,
                Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (m + 1)) = 0 := by
          rw [hcos_eq, two_mul_sin_mul_sum_cos_Icc, h2qw, hm_zero]
        rcases mul_eq_zero.mp hprod0 with h2sin | hsum0
        · rcases mul_eq_zero.mp h2sin with h2 | hsin_w
          · exact absurd h2 two_ne_zero
          · exact absurd hsin_w hm_succ_ne
        · rw [hsum0, zero_div]
      refine tendsto_const_nhds.congr' ?_
      refine eventually_atTop.mpr ⟨m + 1, fun N hN ↦ ?_⟩
      exact (Finset.prod_eq_zero (Finset.mem_range.mpr hN) hterm_zero).symm

/-- Unconditional finite cosine-sum infinite product representation of `Complex.sinc z` for any
positive natural number `1 ≤ q` (as `HasProd`). -/
theorem hasProd_qCosSum_complex {q : ℕ} (hq : 1 ≤ q) (z : ℂ) :
    HasProd
      (fun k : ℕ ↦
        (∑ n ∈ Finset.Icc 1 q,
          Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (k + 1))) / (q : ℂ))
      (Complex.sinc z) :=
  (multipliable_qCosSum_complex hq z).hasProd_iff_tendsto_nat.mpr
    (tendsto_prod_range_qCosSum_complex_sinc hq z)

/-- Finite cosine-sum infinite product formula for `Complex.sin z / z` away from `0` for any
positive natural number `1 ≤ q` (as `HasProd`). -/
theorem qCosSumSincProd_hasProd_complex {q : ℕ} (hq : 1 ≤ q) {z : ℂ} (hz : z ≠ 0) :
    HasProd
      (fun k : ℕ ↦
        (∑ n ∈ Finset.Icc 1 q,
          Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (k + 1))) / (q : ℂ))
      (Complex.sin z / z) := by
  simpa [Complex.sinc_of_ne_zero hz] using hasProd_qCosSum_complex hq z

/-- Finite cosine-sum infinite product formula for `Complex.sin z / z` away from `0` for any
positive natural number `1 ≤ q` (as `∏'`). -/
theorem qCosSumSincProd_complex {q : ℕ} (hq : 1 ≤ q) {z : ℂ} (hz : z ≠ 0) :
    ∏' k : ℕ,
      (∑ n ∈ Finset.Icc 1 q,
        Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (k + 1))) / (q : ℂ) =
      Complex.sin z / z :=
  (qCosSumSincProd_hasProd_complex hq hz).tprod_eq

/-- Partial-product convergence for the finite cosine-sum infinite product for `Complex.sin z / z`
away from `0` for any positive natural number `1 ≤ q`. -/
theorem tendsto_prod_range_qCosSum_complex {q : ℕ} (hq : 1 ≤ q) {z : ℂ} (hz : z ≠ 0) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∏ k ∈ Finset.range N,
        (∑ n ∈ Finset.Icc 1 q,
          Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (k + 1))) / (q : ℂ))
      Filter.atTop (nhds (Complex.sin z / z)) :=
  (qCosSumSincProd_hasProd_complex hq hz).tendsto_prod_nat

/-- Finite cosine-sum infinite product formula for `Complex.sin z / z` with integer base `2 < q`
(as `HasProd`). -/
theorem qCosSumSincProd_int_hasProd_complex {q : ℤ} (hq : 2 < q) {z : ℂ} (hz : z ≠ 0) :
    HasProd
      (fun k : ℕ ↦
        (∑ n ∈ Finset.Icc (1 : ℤ) q,
          Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (k + 1))) / (q : ℂ))
      (Complex.sin z / z) := by
  have hq_nat : (q.natAbs : ℤ) = q := Int.natAbs_of_nonneg (by omega)
  have hq1 : 1 ≤ q.natAbs := by omega
  have h := qCosSumSincProd_hasProd_complex hq1 hz
  refine h.congr_fun fun k ↦ ?_
  have hqC : (q.natAbs : ℂ) = (q : ℂ) := by
    rw [← Int.cast_natCast, hq_nat]
  rw [hqC]
  congr 1
  refine (Finset.sum_bij (fun (n : ℕ) _ ↦ (n : ℤ)) ?_ ?_ ?_ ?_).symm
  · intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    omega
  · intro a _ b _ hab
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    exact ⟨n.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n _
    simp

/-- Finite cosine-sum infinite product formula for `Complex.sin z / z` with integer base `2 < q`
(as `∏'`). -/
theorem qCosSumSincProd_int_complex {q : ℤ} (hq : 2 < q) {z : ℂ} (hz : z ≠ 0) :
    ∏' k : ℕ,
      (∑ n ∈ Finset.Icc (1 : ℤ) q,
        Complex.cos ((2 * (n : ℂ) - 1) * z / (2 * (q : ℂ)) ^ (k + 1))) / (q : ℂ) =
      Complex.sin z / z :=
  (qCosSumSincProd_int_hasProd_complex hq hz).tprod_eq

/-- Unconditional finite cosine-sum infinite product representation of `Real.sinc x` for any
positive natural number `1 ≤ q` (as `HasProd`). -/
theorem hasProd_qCosSum_real {q : ℕ} (hq : 1 ≤ q) (x : ℝ) :
    HasProd
      (fun k : ℕ ↦
        (∑ n ∈ Finset.Icc 1 q,
          Real.cos ((2 * (n : ℝ) - 1) * x / (2 * (q : ℝ)) ^ (k + 1))) / (q : ℝ))
      (Real.sinc x) := by
  refine hasProd_real_of_complex ?_
  have hc := hasProd_qCosSum_complex hq (x : ℂ)
  rw [Complex.sinc_ofReal] at hc
  refine hc.congr_fun fun k ↦ ?_
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_cos, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_one,
    Complex.ofReal_pow]

/-- Finite cosine-sum infinite product formula for `Real.sin x / x` away from `0` for any
positive natural number `1 ≤ q` (as `HasProd`). -/
theorem qCosSumSincProd_hasProd_real {q : ℕ} (hq : 1 ≤ q) {x : ℝ} (hx : x ≠ 0) :
    HasProd
      (fun k : ℕ ↦
        (∑ n ∈ Finset.Icc 1 q,
          Real.cos ((2 * (n : ℝ) - 1) * x / (2 * (q : ℝ)) ^ (k + 1))) / (q : ℝ))
      (Real.sin x / x) := by
  simpa [Real.sinc_of_ne_zero hx] using hasProd_qCosSum_real hq x

/-- Finite cosine-sum infinite product formula for `Real.sin x / x` away from `0` for any
positive natural number `1 ≤ q` (as `∏'`). -/
theorem qCosSumSincProd_real {q : ℕ} (hq : 1 ≤ q) {x : ℝ} (hx : x ≠ 0) :
    ∏' k : ℕ,
      (∑ n ∈ Finset.Icc 1 q,
        Real.cos ((2 * (n : ℝ) - 1) * x / (2 * (q : ℝ)) ^ (k + 1))) / (q : ℝ) =
      Real.sin x / x :=
  (qCosSumSincProd_hasProd_real hq hx).tprod_eq

/-- Partial-product convergence for the finite cosine-sum infinite product for `Real.sin x / x`
away from `0` for any positive natural number `1 ≤ q`. -/
theorem tendsto_prod_range_qCosSum_real {q : ℕ} (hq : 1 ≤ q) {x : ℝ} (hx : x ≠ 0) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∏ k ∈ Finset.range N,
        (∑ n ∈ Finset.Icc 1 q,
          Real.cos ((2 * (n : ℝ) - 1) * x / (2 * (q : ℝ)) ^ (k + 1))) / (q : ℝ))
      Filter.atTop (nhds (Real.sin x / x)) :=
  (qCosSumSincProd_hasProd_real hq hx).tendsto_prod_nat

/-- Finite cosine-sum infinite product formula for `Real.sin x / x` with integer base `2 < q`
(as `HasProd`). -/
theorem qCosSumSincProd_int_hasProd_real {q : ℤ} (hq : 2 < q) {x : ℝ} (hx : x ≠ 0) :
    HasProd
      (fun k : ℕ ↦
        (∑ n ∈ Finset.Icc (1 : ℤ) q,
          Real.cos ((2 * (n : ℝ) - 1) * x / (2 * (q : ℝ)) ^ (k + 1))) / (q : ℝ))
      (Real.sin x / x) := by
  refine hasProd_real_of_complex ?_
  have hc := qCosSumSincProd_int_hasProd_complex hq (Complex.ofReal_ne_zero.mpr hx)
  have hlim : (Complex.sin (x : ℂ) / (x : ℂ)) = ((Real.sin x / x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, ← Complex.ofReal_div]
  rw [hlim] at hc
  refine hc.congr_fun fun k ↦ ?_
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_cos, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_intCast, Complex.ofReal_one,
    Complex.ofReal_pow]

/-- Finite cosine-sum infinite product formula for `Real.sin x / x` with integer base `2 < q`
(as `∏'`). -/
theorem qCosSumSincProd_int_real {q : ℤ} (hq : 2 < q) {x : ℝ} (hx : x ≠ 0) :
    ∏' k : ℕ,
      (∑ n ∈ Finset.Icc (1 : ℤ) q,
        Real.cos ((2 * (n : ℝ) - 1) * x / (2 * (q : ℝ)) ^ (k + 1))) / (q : ℝ) =
      Real.sin x / x :=
  (qCosSumSincProd_int_hasProd_real hq hx).tprod_eq

end Papers.arxiv_2403_09698

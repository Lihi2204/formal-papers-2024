module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, Parvan Parvanov, Rumen
   Uluchev, "Higher Order Approximation of Functions by Modified Goodman-Sharma Operators",
   arXiv:2410.06908v1, https://arxiv.org/abs/2410.06908v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06908.GoodmanSharmaOp

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Commutativity and Sobolev Approximation Properties of Goodman--Sharma Operators

Parvanov--Popov integral representation for $\widetilde{D} U_n g$, commutativity
$U_m U_n = U_n U_m$, Proposition 2.2 `(a)`--`(g)`, and the $W^2(\varphi)$ rate
$\|U_n f - f\| \le \frac{1}{n} \|\widetilde{D} f\|_{L^\infty}$.

## Main declarations

- `Papers.arxiv_2410_06908.weightedSecondDeriv_goodmanSharmaOp_of_mem_W2`,
  `Papers.arxiv_2410_06908.goodmanSharmaOp_inWeightedSobolevW2Zero`,
  `Papers.arxiv_2410_06908.modifiedGoodmanSharmaOp_inWeightedSobolevW2Zero`: Parvanov--Popov
  integral representation and weighted Sobolev regularity of $U_n f$ and $\widetilde{U}_n f$.
- `Papers.arxiv_2410_06908.goodmanSharmaOp_comm`,
  `Papers.arxiv_2410_06908.norm_goodmanSharmaOp_sub_le`: commutativity $U_m U_n = U_n U_m$ and
  rate $\|U_n f - f\| \le \frac{1}{n} \|\widetilde{D} f\|_{L^\infty}$.
- `Papers.arxiv_2410_06908.proposition_2_2_a`,
  `Papers.arxiv_2410_06908.proposition_2_2_b`,
  `Papers.arxiv_2410_06908.proposition_2_2_c`,
  `Papers.arxiv_2410_06908.proposition_2_2_d`,
  `Papers.arxiv_2410_06908.proposition_2_2_e`,
  `Papers.arxiv_2410_06908.proposition_2_2_f`,
  `Papers.arxiv_2410_06908.proposition_2_2_g`: parts `(a)`--`(g)` of Proposition 2.2.

## Source correspondence

- `main.tex` (arXiv:2410.06908v1):
  Proposition 2.2 (`(a)`--`(g)`), Eq. (2.6), and cited
  Parvanov--Popov (1994) Lemma 4.2.
-/

public section

namespace Papers.arxiv_2410_06908

open Filter MeasureTheory Set
open scoped ENNReal Polynomial Topology unitInterval

/-! ### Parvanov--Popov Integral Representation and Proposition 2.2 (a) -/

private lemma tendsto_one_div_add_three :
    Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 3)) atTop (𝓝 0) := by
  have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
  convert h0 using 2 with m; simp only [Function.comp_def, one_div]; push_cast; ring

private lemma weightedSecondDeriv_eq_fun (g : C(unitInterval, ℝ)) :
    weightedSecondDeriv g = weightedSecondDerivFun (evalUnit g) :=
  funext (weightedSecondDeriv_def g)

private lemma ae_abs_weightedSecondDeriv_le {g : C(unitInterval, ℝ)} (hg : InWeightedSobolevW2 g) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      |weightedSecondDeriv g t| ≤ linftyUnitNorm (weightedSecondDeriv g) := by
  have hmem : MemLp (weightedSecondDeriv g) ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    simpa [weightedSecondDeriv_eq_fun] using hg.2.2
  have hm := hmem.aestronglyMeasurable
  have htop : eLpNormEssSup (weightedSecondDeriv g) (volume.restrict (Set.Ioo (0 : ℝ) 1)) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hm]; exact hmem.eLpNorm_lt_top.ne
  filter_upwards [ae_le_eLpNormEssSup (f := weightedSecondDeriv g)
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))] with t ht
  rw [Real.eNorm_eq_ofReal_abs] at ht
  have ht' := ENNReal.toReal_mono htop ht
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at ht'
  rw [linftyUnitNorm_def, eLpNorm_exponent_top hm]
  exact ht'

private lemma abs_deriv_evalUnit_le_endpoint {g : C(unitInterval, ℝ)} (hg : InWeightedSobolevW2 g)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    |deriv (evalUnit g) y| ≤
      |deriv (evalUnit g) (1 / 2)| +
        2 * linftyUnitNorm (weightedSecondDeriv g) *
          (Real.log (1 / 2) - Real.log (min y (1 - y))) := by
  let M : ℝ := linftyUnitNorm (weightedSecondDeriv g); have hM0 : 0 ≤ M := linftyUnitNorm_nonneg _
  by_cases hy : y ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    have hftc := (hg.2.1 y (1 / 2) hy0 hy (by norm_num)).2.integral_deriv_eq_sub
    have hsub : Ioc y (1 / 2) ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht ↦
      ⟨lt_trans hy0 ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩
    have hinterv_ae : ∀ᵐ t, t ∈ Ioc y (1 / 2) → ‖deriv (deriv (evalUnit g)) t‖ ≤ (2 * M) * t⁻¹ := by
      rw [← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (ae_abs_weightedSecondDeriv_le hg),
        ae_restrict_mem measurableSet_Ioc] with t ht_b ht_m
      have htIoo := hsub ht_m
      rw [weightedSecondDeriv_of_mem_Ioo g htIoo, iteratedDeriv_succ, iteratedDeriv_one,
        abs_mul, abs_of_pos (jacobiWeight_pos htIoo)] at ht_b
      have hphi : t * (1 / 2) ≤ jacobiWeight t := by
        rw [jacobiWeight_def]; exact mul_le_mul_of_nonneg_left (by linarith [ht_m.2]) htIoo.1.le
      rw [Real.norm_eq_abs]; calc |deriv (deriv (evalUnit g)) t|
          = (jacobiWeight t * |deriv (deriv (evalUnit g)) t|) / jacobiWeight t :=
              (mul_div_cancel_left₀ _ (jacobiWeight_pos htIoo).ne').symm
        _ ≤ M / jacobiWeight t := div_le_div_of_nonneg_right ht_b (jacobiWeight_pos htIoo).le
        _ ≤ M / (t * (1 / 2)) :=
            div_le_div_of_nonneg_left hM0 (mul_pos htIoo.1 (by norm_num)) hphi
        _ = (2 * M) * t⁻¹ := by field_simp
    have hne : ∀ t ∈ uIcc y (1 / 2), t ≠ 0 := fun t ht ↦ by
      rw [uIcc_of_le hy] at ht; linarith [ht.1]
    have hint_inv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume y (1 / 2) :=
      ContinuousOn.intervalIntegrable fun t ht ↦ (continuousAt_inv₀ (hne t ht)).continuousWithinAt
    have hint_bound : |∫ t in y..(1 / 2), deriv (deriv (evalUnit g)) t| ≤
        (2 * M) * (Real.log (1 / 2) - Real.log y) := by
      rw [← Real.norm_eq_abs, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ Real.hasDerivAt_log (hne t ht)) hint_inv,
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.norm_integral_le_of_norm_le hy hinterv_ae (hint_inv.const_mul _)
    have htri := abs_sub (deriv (evalUnit g) (1 / 2))
      (deriv (evalUnit g) (1 / 2) - deriv (evalUnit g) y)
    rw [sub_sub_cancel] at htri; linarith [hftc ▸ hint_bound]
  · push Not at hy; rw [min_eq_right (by linarith)]
    have hftc := (hg.2.1 (1 / 2) y (by norm_num) hy.le hy1).2.integral_deriv_eq_sub
    have hsub : Ioc (1 / 2) y ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht ↦
      ⟨lt_trans (by norm_num : (0 : ℝ) < 1 / 2) ht.1, lt_of_le_of_lt ht.2 hy1⟩
    have hinterv_ae : ∀ᵐ t, t ∈ Ioc (1 / 2) y →
        ‖deriv (deriv (evalUnit g)) t‖ ≤ (2 * M) * (1 - t)⁻¹ := by
      rw [← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (ae_abs_weightedSecondDeriv_le hg),
        ae_restrict_mem measurableSet_Ioc] with t ht_b ht_m
      have htIoo := hsub ht_m
      rw [weightedSecondDeriv_of_mem_Ioo g htIoo, iteratedDeriv_succ, iteratedDeriv_one,
        abs_mul, abs_of_pos (jacobiWeight_pos htIoo)] at ht_b
      have hphi : (1 / 2) * (1 - t) ≤ jacobiWeight t := by
        rw [jacobiWeight_def]; exact mul_le_mul_of_nonneg_right ht_m.1.le (sub_pos.mpr htIoo.2).le
      rw [Real.norm_eq_abs]; calc |deriv (deriv (evalUnit g)) t|
          = (jacobiWeight t * |deriv (deriv (evalUnit g)) t|) / jacobiWeight t :=
              (mul_div_cancel_left₀ _ (jacobiWeight_pos htIoo).ne').symm
        _ ≤ M / jacobiWeight t := div_le_div_of_nonneg_right ht_b (jacobiWeight_pos htIoo).le
        _ ≤ M / ((1 / 2) * (1 - t)) :=
            div_le_div_of_nonneg_left hM0 (mul_pos (by norm_num) (sub_pos.mpr htIoo.2)) hphi
        _ = (2 * M) * (1 - t)⁻¹ := by field_simp
    have hne : ∀ t ∈ uIcc (1 / 2) y, 1 - t ≠ 0 := fun t ht ↦ by
      rw [uIcc_of_le hy.le] at ht; linarith [ht.2]
    have hint_inv : IntervalIntegrable (fun t : ℝ ↦ (1 - t)⁻¹) volume (1 / 2) y :=
      ContinuousOn.intervalIntegrable fun t ht ↦
        ((continuousAt_const.sub continuousAt_id).inv₀ (hne t ht)).continuousWithinAt
    have hder : ∀ t ∈ uIcc (1 / 2) y, HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s)) (1 - t)⁻¹ t :=
      fun t ht ↦ (((Real.hasDerivAt_log (hne t ht)).comp t
        (by simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t))).neg).congr_deriv
        (by ring)
    have hint_bound : |∫ t in (1 / 2)..y, deriv (deriv (evalUnit g)) t| ≤
        (2 * M) * (Real.log (1 / 2) - Real.log (1 - y)) := by
      rw [← show ∫ t in (1 / 2)..y, (2 * M) * (1 - t)⁻¹ =
            (2 * M) * (Real.log (1 / 2) - Real.log (1 - y)) from by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_inv,
            show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; ring, ← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le hy.le hinterv_ae (hint_inv.const_mul _)
    have htri := abs_add_le (deriv (evalUnit g) (1 / 2))
      (deriv (evalUnit g) y - deriv (evalUnit g) (1 / 2))
    rw [add_sub_cancel] at htri; linarith [hftc ▸ hint_bound]

private lemma tendsto_bernstein_mul_deriv_endpoints {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    {g : C(unitInterval, ℝ)} (hg : InWeightedSobolevW2 g) :
    Tendsto (fun m : ℕ ↦
        bernsteinBasis n (k : ℤ) ((1 : ℝ) / ((m : ℝ) + 3)) *
          deriv (evalUnit g) ((1 : ℝ) / ((m : ℝ) + 3))) atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦
        bernsteinBasis n (k : ℤ) (1 - (1 : ℝ) / ((m : ℝ) + 3)) *
          deriv (evalUnit g) (1 - (1 : ℝ) / ((m : ℝ) + 3))) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun m ↦ (1 : ℝ) / ((m : ℝ) + 3)
  let M : ℝ := linftyUnitNorm (weightedSecondDeriv g); have hM0 : 0 ≤ M := linftyUnitNorm_nonneg _
  let C : ℝ := ((n.choose k : ℕ) : ℝ) * (|deriv (evalUnit g) (1 / 2)| + 2 * M * |Real.log (1 / 2)|)
  let D : ℝ := ((n.choose k : ℕ) : ℝ) * (2 * M)
  have hlim_rhs : Tendsto (fun m : ℕ ↦ C * a m + D * (-(a m * Real.log (a m)))) atTop (𝓝 0) := by
    have hmul_log : Tendsto (fun m : ℕ ↦ a m * Real.log (a m)) atTop (𝓝 0) := by
      simpa [Function.comp_def, a] using
        (Real.continuous_mul_log.tendsto 0).comp tendsto_one_div_add_three
    simpa [a] using (tendsto_one_div_add_three.const_mul C).add (hmul_log.neg.const_mul D)
  have hB_min : ∀ {y : ℝ}, y ∈ unitInterval →
      bernsteinBasis n (k : ℤ) y ≤ ((n.choose k : ℕ) : ℝ) * min y (1 - y) := by
    intro y hy; rw [bernsteinBasis_ofNat, mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (Nat.cast_nonneg _)
    · calc y ^ k * (1 - y) ^ (n - k) ≤ y ^ 1 * 1 :=
            mul_le_mul (pow_le_pow_of_le_one hy.1 hy.2 hk1)
              (pow_le_one₀ (sub_nonneg.mpr hy.2) (sub_le_self 1 hy.1))
              (pow_nonneg (sub_nonneg.mpr hy.2) _) (pow_nonneg hy.1 1)
        _ = y := by ring
    · calc y ^ k * (1 - y) ^ (n - k) ≤ 1 * (1 - y) ^ 1 :=
            mul_le_mul (pow_le_one₀ hy.1 hy.2)
              (pow_le_pow_of_le_one (sub_nonneg.mpr hy.2) (sub_le_self 1 hy.1) (by omega))
              (pow_nonneg (sub_nonneg.mpr hy.2) _) zero_le_one
        _ = 1 - y := by ring
  have hstep : ∀ {y : ℝ} {r : ℝ}, 0 < y → y < 1 → min y (1 - y) = r →
      ‖bernsteinBasis n (k : ℤ) y * deriv (evalUnit g) y‖ ≤ C * r + D * (-(r * Real.log r)) := by
    intro y r hy0 hy1 hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bernsteinBasis_nonneg ⟨hy0.le, hy1.le⟩ n (k : ℤ))]
    have hd1 := abs_deriv_evalUnit_le_endpoint hg hy0 hy1; rw [hr] at hd1
    have hd2 : |deriv (evalUnit g) y| ≤
        (|deriv (evalUnit g) (1 / 2)| + 2 * M * |Real.log (1 / 2)|) + (2 * M) * (-Real.log r) := by
      have := le_abs_self (Real.log (1 / 2)); nlinarith
    have hr0 : 0 ≤ r := hr ▸ le_min hy0.le (sub_nonneg.mpr hy1.le)
    calc bernsteinBasis n (k : ℤ) y * |deriv (evalUnit g) y|
        ≤ (((n.choose k : ℕ) : ℝ) * r) * _ :=
          mul_le_mul (hr ▸ hB_min ⟨hy0.le, hy1.le⟩) hd2 (abs_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) hr0)
      _ = C * r + D * (-(r * Real.log r)) := by dsimp [C, D]; ring
  have ha_pos : ∀ m : ℕ, 0 < a m := fun _ ↦ by dsimp only [a]; positivity
  have ha_half : ∀ m : ℕ, a m ≤ 1 / 2 := fun m ↦
    one_div_le_one_div_of_le (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) m; linarith)
  refine ⟨squeeze_zero_norm (fun m ↦ hstep (ha_pos m) (by linarith [ha_half m])
      (min_eq_left (by linarith [ha_half m]))) hlim_rhs,
    squeeze_zero_norm (fun m ↦ hstep (by linarith [ha_half m]) (by linarith [ha_pos m])
      (by rw [sub_sub_cancel]; exact min_eq_right (by linarith [ha_half m]))) hlim_rhs⟩

private lemma tendsto_integral_subintervals_Ioo {H : ℝ → ℝ}
    (hH : IntegrableOn H (Set.Ioo (0 : ℝ) 1)) :
    Tendsto
      (fun m : ℕ ↦ ∫ t in ((1 : ℝ) / ((m : ℝ) + 3))..(1 - (1 : ℝ) / ((m : ℝ) + 3)), H t)
      atTop (𝓝 (∫ t in (0 : ℝ)..1, H t)) := by
  let a : ℕ → ℝ := fun m ↦ (1 : ℝ) / ((m : ℝ) + 3); let b : ℕ → ℝ := fun m ↦ 1 - a m
  have ha_pos : ∀ m : ℕ, 0 < a m := fun _ ↦ by dsimp only [a]; positivity
  have ha_half : ∀ m : ℕ, a m < 1 / 2 := fun m ↦
    one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2)
      (by have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith)
  have hab : ∀ m : ℕ, a m ≤ b m := fun m ↦ by dsimp only [b]; linarith [ha_half m]
  have hb_lt1 : ∀ m : ℕ, b m < 1 := fun m ↦ by dsimp only [b]; linarith [ha_pos m]
  have hb_tendsto : Tendsto b atTop (𝓝 1) := by
    simpa [b, a] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_three
  let μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  rw [show (fun m : ℕ ↦ ∫ t in (a m)..(b m), H t) =
      fun m : ℕ ↦ ∫ t, (Set.Ioc (a m) (b m)).indicator H t ∂μ from by
      ext m; rw [intervalIntegral.integral_of_le (hab m)]
      have hsub : Set.Ioc (a m) (b m) ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht ↦
        ⟨lt_trans (ha_pos m) ht.1, lt_of_le_of_lt ht.2 (hb_lt1 m)⟩
      dsimp [μ]; rw [MeasureTheory.integral_indicator measurableSet_Ioc,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub],
    intervalIntegral.integral_of_le zero_le_one,
    (MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc).symm]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖H t‖)
    (Filter.Eventually.of_forall fun _ ↦ hH.aestronglyMeasurable.indicator measurableSet_Ioc)
    (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun t ↦
      norm_indicator_le_norm_self H t) hH.norm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_order.mp tendsto_one_div_add_three).2 t ht.1,
    (tendsto_order.mp hb_tendsto).1 t ht.2] with m hma hmb
  exact (Set.indicator_of_mem (⟨hma, hmb.le⟩ : t ∈ Set.Ioc (a m) (b m)) H).symm

private lemma integrableOn_bernstein_mul_weightedSecondDeriv {n k : ℕ}
    {g : C(unitInterval, ℝ)} (hg : InWeightedSobolevW2 g) :
    IntegrableOn (fun t : ℝ ↦ bernsteinBasis (n - 2) ((k : ℤ) - 1) t * weightedSecondDeriv g t)
      (Set.Ioo (0 : ℝ) 1) := by
  have hcont := (contDiff_bernsteinBasis (n - 2) ((k : ℤ) - 1)).continuous
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  have hB : MemLp (bernsteinBasis (n - 2) ((k : ℤ) - 1)) ⊤
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine memLp_top_of_bound hcont.aestronglyMeasurable (max C 0) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]; filter_upwards with t ht
    rw [Real.norm_eq_abs]; exact (hC t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _)
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  exact (hB.fun_mul hg.2.2).integrable le_top

/-- Parvanov--Popov integral representation of $\widetilde{D}(U_n g)$ for $g \in W^2(\varphi)[0, 1]$
(Parvanov--Popov 1994, Lemma 4.2 proof). -/
theorem weightedSecondDeriv_goodmanSharmaOp_of_mem_W2 {n : ℕ} (hn : 2 ≤ n)
    {g : C(unitInterval, ℝ)} (hg : InWeightedSobolevW2 g) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    weightedSecondDeriv (goodmanSharmaOp n g) x =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        bernsteinBasis n (k : ℤ) x *
          (((n : ℝ) - 1) * ∫ t in (0 : ℝ)..1,
            bernsteinBasis (n - 2) ((k : ℤ) - 1) t * weightedSecondDeriv g t) := by
  rw [← goodmanSharmaOpFun_evalUnit n g,
    weightedSecondDeriv_goodmanSharmaOpFun_discrete hn (evalUnit g) hx]
  simp only [goodmanSharmaCoeffFun_evalUnit]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  rw [mul_comm _ (bernsteinBasis n (k : ℤ) x)]; congr 1
  let G : ℝ → ℝ := evalUnit g
  let w : ℝ → ℝ := fun t ↦ ((n : ℝ) - 1) * bernsteinBasis n (k : ℤ) t
  let w' : ℝ → ℝ := fun t ↦ (n : ℝ) * ((n : ℝ) - 1) *
    (bernsteinBasis (n - 1) ((k : ℤ) - 1) t - bernsteinBasis (n - 1) (k : ℤ) t)
  let w'' : ℝ → ℝ := fun t ↦ (n : ℝ) * ((n : ℝ) - 1) ^ 2 *
    (bernsteinBasis (n - 2) ((k : ℤ) - 2) t - 2 * bernsteinBasis (n - 2) ((k : ℤ) - 1) t +
      bernsteinBasis (n - 2) (k : ℤ) t)
  have hw_smooth : ContDiff ℝ (⊤ : ℕ∞) w := contDiff_const.mul (contDiff_bernsteinBasis n (k : ℤ))
  have hw'_smooth : ContDiff ℝ (⊤ : ℕ∞) w' := contDiff_const.mul
    ((contDiff_bernsteinBasis (n - 1) ((k : ℤ) - 1)).sub (contDiff_bernsteinBasis (n - 1) (k : ℤ)))
  have hw'_deriv : ∀ t : ℝ, HasDerivAt w' (w'' t) t := fun t ↦ by
    refine (((hasDerivAt_bernsteinBasis (by omega : 1 ≤ n - 1) ((k : ℤ) - 1) t).sub
      (hasDerivAt_bernsteinBasis (by omega : 1 ≤ n - 1) (k : ℤ) t)).const_mul
        ((n : ℝ) * ((n : ℝ) - 1))).congr_deriv ?_
    rw [show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring,
      show (k : ℤ) - 1 - 1 = (k : ℤ) - 2 by omega, show n - 1 - 1 = n - 2 by omega]
    dsimp [w'']; ring
  let a : ℕ → ℝ := fun m ↦ (1 : ℝ) / ((m : ℝ) + 3); let b : ℕ → ℝ := fun m ↦ 1 - a m
  have ha_pos : ∀ m, 0 < a m := fun _ ↦ by dsimp only [a]; positivity
  have ha_half : ∀ m, a m < 1 / 2 := fun m ↦
    one_div_lt_one_div_of_lt (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) m; linarith)
  have hab : ∀ m, a m ≤ b m := fun m ↦ by dsimp only [b]; linarith [ha_half m]
  have hb_lt1 : ∀ m, b m < 1 := fun m ↦ by dsimp only [b]; linarith [ha_pos m]
  have hb_tendsto : Tendsto b atTop (𝓝 1) := by
    simpa [b, a] using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_three
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnk : ((n : ℝ) - (k : ℝ)) ≠ 0 := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega); linarith
  have hibp_m : ∀ m : ℕ,
      (((n : ℝ) * ((n : ℝ) - 1)) / ((k : ℝ) * ((n : ℝ) - (k : ℝ)))) *
        (((n : ℝ) - 1) * ∫ t in (a m)..(b m),
          bernsteinBasis (n - 2) ((k : ℤ) - 1) t * weightedSecondDeriv g t) =
      w (b m) * deriv G (b m) - w (a m) * deriv G (a m) -
        w' (b m) * G (b m) + w' (a m) * G (a m) + ∫ t in (a m)..(b m), w'' t * G t := by
    intro m; obtain ⟨hac1, hac2⟩ := hg.2.1 (a m) (b m) (ha_pos m) (hab m) (hb_lt1 m)
    have hw_deriv : ∀ t : ℝ, HasDerivAt w (w' t) t := fun t ↦
      ((hasDerivAt_bernsteinBasis (by omega) (k : ℤ) t).const_mul ((n : ℝ) - 1)).congr_deriv
        (by dsimp [w']; ring)
    have ibp1 := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      ((hw_smooth.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval) hac2
      (Filter.Eventually.of_forall fun t _ ↦ hw_deriv t)
      (by filter_upwards [hac2.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hmem
          exact (ht (uIoc_subset_uIcc hmem)).hasDerivAt)
    have ibp2 := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      ((hw'_smooth.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval) hac1
      (Filter.Eventually.of_forall fun t _ ↦ hw'_deriv t)
      (by filter_upwards [hac1.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hmem
          exact (ht (uIoc_subset_uIcc hmem)).hasDerivAt)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr (fun t ht ↦ ?_ : EqOn _ (fun t ↦ w t * deriv (deriv G) t) _),
      ibp1, ibp2]
    · dsimp [G]; ring
    · rw [uIcc_of_le (hab m)] at ht
      have htIoo : t ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le (ha_pos m) ht.1, lt_of_le_of_lt ht.2 (hb_lt1 m)⟩
      rw [weightedSecondDeriv_of_mem_Ioo g htIoo, iteratedDeriv_succ, iteratedDeriv_one]
      have habs := jacobiWeight_mul_bernsteinBasis hn ((k : ℤ) - 1) t
      rw [show (k : ℤ) - 1 + 1 = (k : ℤ) by omega,
        show (((k : ℤ) - 1 : ℤ) : ℝ) + 1 = (k : ℝ) by push_cast; ring,
        show (n : ℝ) - (((k : ℤ) - 1 : ℤ) : ℝ) - 1 = (n : ℝ) - (k : ℝ) by push_cast; ring] at habs
      dsimp [w, G]
      calc ((n : ℝ) * ((n : ℝ) - 1) / ((k : ℝ) * ((n : ℝ) - (k : ℝ)))) *
            (((n : ℝ) - 1) * (bernsteinBasis (n - 2) ((k : ℤ) - 1) t *
              (jacobiWeight t * deriv (deriv (evalUnit g)) t)))
          = ((n : ℝ) * ((n : ℝ) - 1) / ((k : ℝ) * ((n : ℝ) - (k : ℝ)))) *
              ((n : ℝ) - 1) * (jacobiWeight t * bernsteinBasis (n - 2) ((k : ℤ) - 1) t) *
              deriv (deriv (evalUnit g)) t := by ring
        _ = (↑n - 1) * bernsteinBasis n (↑k) t * deriv (deriv (evalUnit g)) t := by
            rw [habs]; field_simp
  have hlim_lhs := ((tendsto_integral_subintervals_Ioo
    (integrableOn_bernstein_mul_weightedSecondDeriv (n := n) (k := k) hg)).const_mul
      ((n : ℝ) - 1)).const_mul (((n : ℝ) * ((n : ℝ) - 1)) / ((k : ℝ) * ((n : ℝ) - (k : ℝ))))
  obtain ⟨hend0, hend1⟩ := tendsto_bernstein_mul_deriv_endpoints hk1 hkn hg
  have hG_cont_0 : Tendsto (fun m ↦ G (a m)) atTop (𝓝 (g 0)) := by
    simpa [G, Function.comp_def, evalUnit_zero, a, one_div] using
      ((continuousOn_evalUnit g) 0 unitInterval.zero_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_one_div_add_three
          (Filter.Eventually.of_forall fun m ↦ ⟨(ha_pos m).le, (ha_half m).le.trans (by norm_num)⟩))
  have hG_cont_1 : Tendsto (fun m ↦ G (b m)) atTop (𝓝 (g 1)) := by
    simpa [G, Function.comp_def, evalUnit_one] using
      ((continuousOn_evalUnit g) 1 unitInterval.one_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb_tendsto
          (Filter.Eventually.of_forall fun m ↦
            ⟨by dsimp only [b]; linarith [ha_half m], (hb_lt1 m).le⟩))
  have hw''_cont : Continuous w'' := (contDiff_const.mul
    (((contDiff_bernsteinBasis (n - 2) ((k : ℤ) - 2)).sub
      (contDiff_const.mul (contDiff_bernsteinBasis (n - 2) ((k : ℤ) - 1)))).add
      (contDiff_bernsteinBasis (n - 2) (k : ℤ)))).continuous
  have hlim_rhs := (((((by simpa [w, G, a, b, mul_assoc] using hend1.const_mul ((n : ℝ) - 1) :
      Tendsto (fun m ↦ w (b m) * deriv G (b m)) atTop (𝓝 0)).sub
    (by simpa [w, G, a, mul_assoc] using hend0.const_mul ((n : ℝ) - 1) :
      Tendsto (fun m ↦ w (a m) * deriv G (a m)) atTop (𝓝 0))).sub
    (((hw'_smooth.continuous.tendsto 1).comp hb_tendsto).mul hG_cont_1)).add
    (((hw'_smooth.continuous.tendsto 0).comp tendsto_one_div_add_three).mul hG_cont_0)).add
    (tendsto_integral_subintervals_Ioo ((ContinuousOn.integrableOn_Icc
      (hw''_cont.continuousOn.mul (continuousOn_evalUnit g))).mono_set Ioo_subset_Icc_self)))
  have heq_lim := tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun m ↦ (hibp_m m).symm)
  simp only [Pi.mul_apply, zero_sub, neg_zero] at heq_lim
  have hi_b : ∀ j : ℤ,
      IntervalIntegrable (fun t : ℝ ↦ ((n : ℝ) - 1) * (bernsteinBasis (n - 2) j t * G t))
      volume 0 1 := fun j ↦ (intervalIntegrable_bernstein_mul_evalUnit _ j g).const_mul _
  have hint_w'' : ∫ t in (0 : ℝ)..1, w'' t * G t = (n : ℝ) * ((n : ℝ) - 1) *
      ((((n : ℝ) - 1) * ∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 2) t * G t) -
        2 * (((n : ℝ) - 1) * ∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 1) t * G t) +
        ((n : ℝ) - 1) * ∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) (k : ℤ) t * G t) := by
    rw [show (fun t : ℝ ↦ w'' t * G t) = fun t : ℝ ↦ ((n : ℝ) * ((n : ℝ) - 1)) *
        (((n : ℝ) - 1) * (bernsteinBasis (n - 2) ((k : ℤ) - 2) t * G t) -
          2 * (((n : ℝ) - 1) * (bernsteinBasis (n - 2) ((k : ℤ) - 1) t * G t)) +
          ((n : ℝ) - 1) * (bernsteinBasis (n - 2) (k : ℤ) t * G t)) from by
          ext t; dsimp [w'']; ring,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hi_b _).sub ((hi_b _).const_mul 2)) (hi_b _),
      intervalIntegral.integral_sub (hi_b _) ((hi_b _).const_mul 2)]
    simp only [intervalIntegral.integral_const_mul]
  have hu_km1 : (if k = 1 then g 0 else 0) +
      ((n : ℝ) - 1) * ∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 2) t * G t =
      goodmanSharmaCoeff n (k - 1) g := by
    by_cases hk_eq1 : k = 1
    · subst hk_eq1; rw [show bernsteinBasis (n - 2) (((1 : ℕ) : ℤ) - 2) = fun _ ↦ (0 : ℝ) from
        funext (bernsteinBasis_of_neg _ (by omega))]; simp [G]
    · simp only [hk_eq1, ↓reduceIte, zero_add]
      rw [goodmanSharmaCoeff_of_lt (by omega) (by omega),
        show ((k - 1 : ℕ) : ℤ) - 1 = (k : ℤ) - 2 by omega]
  have hu_kp1 : (if k = n - 1 then g 1 else 0) +
      ((n : ℝ) - 1) * ∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) (k : ℤ) t * G t =
      goodmanSharmaCoeff n (k + 1) g := by
    by_cases hk_eqn1 : k = n - 1
    · subst hk_eqn1; rw [show bernsteinBasis (n - 2) ((n - 1 : ℕ) : ℤ) = fun _ ↦ (0 : ℝ) from
        funext (bernsteinBasis_of_gt (by omega)),
        show n - 1 + 1 = n by omega, goodmanSharmaCoeff_self (by omega)]; simp
    · simp only [hk_eqn1, ↓reduceIte, zero_add]
      rw [goodmanSharmaCoeff_of_lt (by omega) (by omega),
        show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega]
  have hw'0 : w' 0 * g 0 = (n : ℝ) * ((n : ℝ) - 1) * (if k = 1 then g 0 else 0) := by
    dsimp [w']; rw [bernsteinBasis_zero_eval, bernsteinBasis_zero_eval]
    simp only [show (k : ℤ) ≠ 0 by omega, ↓reduceIte, sub_zero,
      show (k : ℤ) - 1 = 0 ↔ k = 1 by omega]
    split_ifs <;> ring
  have hw'1 : -(w' 1 * g 1) = (n : ℝ) * ((n : ℝ) - 1) * (if k = n - 1 then g 1 else 0) := by
    dsimp [w']; rw [bernsteinBasis_one_eval, bernsteinBasis_one_eval]
    simp only [show (k : ℤ) - 1 ≠ ((n - 1 : ℕ) : ℤ) by omega, ↓reduceIte, zero_sub,
      show (k : ℤ) = ((n - 1 : ℕ) : ℤ) ↔ k = n - 1 by omega]; split_ifs <;> ring
  rw [hint_w''] at heq_lim
  set I0 := ((n : ℝ) - 1) * ∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 2) t * G t
  set I1 := ((n : ℝ) - 1) * ∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 1) t * G t
  set I2 := ((n : ℝ) - 1) * ∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) (k : ℤ) t * G t
  set J := ((n : ℝ) - 1) * ∫ t in (0 : ℝ)..1,
    bernsteinBasis (n - 2) ((k : ℤ) - 1) t * weightedSecondDeriv g t
  have hrhs : -(w' 1 * g 1) + w' 0 * g 0 + (n : ℝ) * ((n : ℝ) - 1) * (I0 - 2 * I1 + I2) =
      (n : ℝ) * ((n : ℝ) - 1) *
        (goodmanSharmaCoeff n (k + 1) g - 2 * goodmanSharmaCoeff n k g +
          goodmanSharmaCoeff n (k - 1) g) := by
    have hI1 : I1 = goodmanSharmaCoeff n k g := by
      dsimp [I1]; rw [goodmanSharmaCoeff_of_lt (by omega) (by omega)]
    rw [hw'1, hw'0, ← hu_kp1, ← hu_km1, ← hI1]; ring
  rw [hrhs] at heq_lim
  have heq_J : ((n : ℝ) * ((n : ℝ) - 1) / ((k : ℝ) * ((n : ℝ) - (k : ℝ)))) * J =
      (n : ℝ) * ((n : ℝ) - 1) *
        (goodmanSharmaCoeff n (k + 1) g - 2 * goodmanSharmaCoeff n k g +
          goodmanSharmaCoeff n (k - 1) g) := heq_lim
  have h1 := mul_left_cancel₀ (mul_ne_zero hn0 hn1)
    ((by ring : ((n : ℝ) * ((n : ℝ) - 1) / ((k : ℝ) * ((n : ℝ) - (k : ℝ)))) * J =
      (n : ℝ) * ((n : ℝ) - 1) * (J / ((k : ℝ) * ((n : ℝ) - (k : ℝ))))).symm.trans heq_J)
  dsimp [J] at h1; rw [← h1, mul_div_cancel₀ _ (mul_ne_zero hk0 hnk)]

private theorem contDiff_iteratedDeriv_two {p : ℝ → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv 2 p) := by
  have hcomp : ∀ r : ℕ, iteratedDeriv r (iteratedDeriv 2 p) = iteratedDeriv (r + 2) p := by
    intro r; induction r with
    | zero => simp
    | succ r ih =>
      rw [iteratedDeriv_succ, ih, show r + 1 + 2 = (r + 2) + 1 by omega]
      exact (iteratedDeriv_succ (n := r + 2) (f := p)).symm
  rw [contDiff_infty]; intro m; apply contDiff_of_differentiable_iteratedDeriv; intro r _
  rw [hcomp]; exact hp.differentiable_iteratedDeriv (r + 2)
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top (r + 2)))

/-- Every `goodmanSharmaOp n f` is a polynomial, hence belongs to $W^2_0(\varphi)[0, 1]$
and has $\widetilde{D}(U_n f) \in W^2(\varphi)[0, 1]$. -/
theorem goodmanSharmaOp_inWeightedSobolevW2Zero (n : ℕ) (f : C(unitInterval, ℝ)) :
    InWeightedSobolevW2Zero (goodmanSharmaOp n f) ∧
      InWeightedSobolevW2Fun (weightedSecondDeriv (goodmanSharmaOp n f)) := by
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦
      ∑ k ∈ Finset.range (n + 1), goodmanSharmaCoeff n k f * bernsteinBasis n (k : ℤ) x) :=
    ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_bernsteinBasis n (k : ℤ))
  have hmain := restrictUnit_inWeightedSobolevW2Zero_of_contDiff hp
  dsimp only at hmain
  rwa [show ContinuousMap.mk (unitInterval.domRestrict (fun x : ℝ ↦
      ∑ k ∈ Finset.range (n + 1), goodmanSharmaCoeff n k f * bernsteinBasis n (k : ℤ) x))
      hp.continuous.continuousOn.domRestrict = goodmanSharmaOp n f from by ext x; rfl] at hmain

/-- Every `modifiedGoodmanSharmaOp n f` is a polynomial, hence belongs to $W^2_0(\varphi)[0, 1]$
and has $\widetilde{D}(\widetilde{U}_n f) \in W^2(\varphi)[0, 1]$. -/
theorem modifiedGoodmanSharmaOp_inWeightedSobolevW2Zero (n : ℕ) (f : C(unitInterval, ℝ)) :
    InWeightedSobolevW2Zero (modifiedGoodmanSharmaOp n f) ∧
      InWeightedSobolevW2Fun (weightedSecondDeriv (modifiedGoodmanSharmaOp n f)) := by
  let bSmooth : ℤ → ℝ → ℝ := fun k x ↦
    bernsteinBasis n k x - (1 / (n : ℝ)) * (jacobiWeight x * iteratedDeriv 2 (bernsteinBasis n k) x)
  have hbSmooth : ∀ k : ℤ, ContDiff ℝ (⊤ : ℕ∞) (bSmooth k) := fun k ↦
    (contDiff_bernsteinBasis n k).sub (contDiff_const.mul
      ((contDiff_id.mul (contDiff_const.sub contDiff_id)).mul
        (contDiff_iteratedDeriv_two (contDiff_bernsteinBasis n k))))
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦
      ∑ k ∈ Finset.range (n + 1), goodmanSharmaCoeff n k f * bSmooth (k : ℤ) x) :=
    ContDiff.sum fun k _ ↦ contDiff_const.mul (hbSmooth (k : ℤ))
  have hres : ContinuousMap.mk (unitInterval.domRestrict (fun x : ℝ ↦
      ∑ k ∈ Finset.range (n + 1), goodmanSharmaCoeff n k f * bSmooth (k : ℤ) x))
      hp.continuous.continuousOn.domRestrict = modifiedGoodmanSharmaOp n f := by
    ext x; simp only [ContinuousMap.coe_mk, unitInterval.domRestrict_apply,
      modifiedGoodmanSharmaOp_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; dsimp [bSmooth]; rw [modifiedBernsteinBasis_def]; congr 2
    rcases x.2.1.eq_or_lt with hx0 | hx0
    · simp [← hx0]
    rcases x.2.2.eq_or_lt with hx1 | hx1
    · simp [hx1]
    exact (weightedSecondDerivFun_of_mem_Ioo _ ⟨hx0, hx1⟩).symm
  have hmain := restrictUnit_inWeightedSobolevW2Zero_of_contDiff hp
  dsimp only at hmain; rwa [hres] at hmain

/-- **Proposition 2.2 (a)**: $\widetilde{D} U_n f = U_n \widetilde{D} f$ for
$f \in W^2_0(\varphi)[0, 1]$ and $n \ge 2$ (`main.tex` Proposition 2.2,
Parvanov--Popov 1994 Lemma 4.2). -/
theorem proposition_2_2_a {n : ℕ} (hn : 2 ≤ n) {f : C(unitInterval, ℝ)}
    (hf : InWeightedSobolevW2Zero f) :
    weightedSecondDeriv (goodmanSharmaOp n f) =
      evalUnit (goodmanSharmaOpFun n (weightedSecondDeriv f)) := by
  ext x
  by_cases hx : x ∈ unitInterval
  · rw [evalUnit_of_mem _ hx, goodmanSharmaOpFun_apply]
    rcases hx.1.eq_or_lt with hx0 | hx0
    · subst hx0; simp only [weightedSecondDeriv_zero, bernsteinBasis_zero_eval]
      rw [Finset.sum_eq_single 0 (fun _ _ hb ↦ by simp [hb])
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]; simp
    rcases hx.2.eq_or_lt with hx1 | hx1
    · subst hx1; simp only [weightedSecondDeriv_one, bernsteinBasis_one_eval]
      rw [Finset.sum_eq_single n (fun j _ hb ↦ by simp [show (j : ℤ) ≠ (n : ℤ) by omega])
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
      simp [Nat.ne_of_gt (by omega : 0 < n)]
    · rw [weightedSecondDeriv_goodmanSharmaOp_of_mem_W2 hn hf.1 ⟨hx0, hx1⟩,
        show n + 1 = (n - 1) + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ',
        show Finset.Icc 1 (n - 1) = (Finset.range (n - 1)).image (· + 1) from by
          ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          exact ⟨fun ⟨hj1, hjm⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨r, hr, h⟩ ↦ by omega⟩,
        Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      simp only [Nat.cast_zero, goodmanSharmaCoeffFun_zero, weightedSecondDeriv_zero, zero_mul]
      rw [show goodmanSharmaCoeffFun n (n - 1 + 1) (weightedSecondDeriv f) = 0 by
        rw [show n - 1 + 1 = n by omega,
          goodmanSharmaCoeffFun_self (Nat.ne_of_gt (by omega : 0 < n)), weightedSecondDeriv_one],
        zero_mul, add_zero, add_zero]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have := Finset.mem_range.mp hr
      rw [goodmanSharmaCoeffFun_of_lt (by omega) (by omega), mul_comm]
  · rw [weightedSecondDeriv_def,
      weightedSecondDerivFun_of_notMem_Ioo _ (fun h ↦ hx (Ioo_subset_Icc_self h)),
      evalUnit_def, dite_eq_right_iff.mpr (fun h ↦ absurd h hx)]

/-- Pointwise evaluation on `unitInterval` of Proposition 2.2 `(a)`. -/
theorem proposition_2_2_a_apply {n : ℕ} (hn : 2 ≤ n) {f : C(unitInterval, ℝ)}
    (hf : InWeightedSobolevW2Zero f) (x : unitInterval) :
    weightedSecondDeriv (goodmanSharmaOp n f) (x : ℝ) =
      goodmanSharmaOpFun n (weightedSecondDeriv f) x := by
  simpa [evalUnit_of_mem _ x.2] using congr_fun (proposition_2_2_a hn hf) (x : ℝ)

/-! ### Commutativity of $U_m$ and $U_n$ via the Eigenbasis of $\widetilde{D}$ -/

private noncomputable def restrictPoly (P : ℝ[X]) : C(unitInterval, ℝ) :=
  ⟨fun x : unitInterval ↦ P.eval (x : ℝ), P.continuous.comp continuous_subtype_val⟩

private noncomputable def polyGoodmanSharmaOp (n : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun P := ∑ k ∈ Finset.range (n + 1),
    goodmanSharmaCoeff n k (restrictPoly P) • bernsteinPolynomial ℝ n k
  map_add' P Q := by
    rw [show restrictPoly (P + Q) = restrictPoly P + restrictPoly Q by ext x; simp [restrictPoly],
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [goodmanSharmaCoeff_add, add_smul]
  map_smul' c P := by
    rw [show restrictPoly (c • P) = c • restrictPoly P by ext x; simp [restrictPoly],
      RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [goodmanSharmaCoeff_smul, mul_smul]

private lemma goodmanSharmaOp_eq_restrictPoly_coeffs (n : ℕ) (f : C(unitInterval, ℝ)) :
    goodmanSharmaOp n f =
      restrictPoly (∑ k ∈ Finset.range (n + 1),
        goodmanSharmaCoeff n k f • bernsteinPolynomial ℝ n k) := by
  ext x; simp only [goodmanSharmaOp_apply, restrictPoly, ContinuousMap.coe_mk]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [bernsteinBasis_ofNat, bernsteinPolynomial]

private lemma goodmanSharmaOp_restrictPoly (n : ℕ) (P : ℝ[X]) :
    goodmanSharmaOp n (restrictPoly P) = restrictPoly (polyGoodmanSharmaOp n P) :=
  goodmanSharmaOp_eq_restrictPoly_coeffs n (restrictPoly P)

private noncomputable def polyWeightedSecondDeriv : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun P := (Polynomial.X * (1 - Polynomial.X)) * Polynomial.derivative (Polynomial.derivative P)
  map_add' P Q := by simp [mul_add]
  map_smul' c P := by simp

private def eigenvalD (r : ℕ) : ℝ := -((r * (r - 1) : ℕ) : ℝ)

private lemma eigenvalD_injective {r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (h : eigenvalD r₁ = eigenvalD r₂) : r₁ = r₂ := by
  have hnat : r₁ * (r₁ - 1) = r₂ * (r₂ - 1) := by exact_mod_cast neg_inj.mp h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := Nat.mul_le_mul_left r₁ (Nat.sub_le r₁ 1)
    have h2 : (r₁ + 1) * r₁ ≤ r₂ * (r₂ - 1) := Nat.mul_le_mul (by omega) (by omega); nlinarith
  · have h1 := Nat.mul_le_mul_left r₂ (Nat.sub_le r₂ 1)
    have h2 : (r₂ + 1) * r₂ ≤ r₁ * (r₁ - 1) := Nat.mul_le_mul (by omega) (by omega); nlinarith

private lemma polyWeightedSecondDeriv_X_pow (r : ℕ) :
    ∃ Q : ℝ[X], (∀ k : ℕ, r ≤ k → Q.coeff k = 0) ∧
      polyWeightedSecondDeriv (Polynomial.X ^ r) = eigenvalD r • Polynomial.X ^ r + Q := by
  rcases r with _ | _ | r
  · exact ⟨0, by simp, by simp [polyWeightedSecondDeriv, eigenvalD]⟩
  · exact ⟨0, by simp, by simp [polyWeightedSecondDeriv, eigenvalD]⟩
  · refine ⟨(((r + 2) * (r + 1) : ℕ) : ℝ) • Polynomial.X ^ (r + 1), fun k hk ↦ ?_, ?_⟩
    · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      rw [Polynomial.natDegree_smul_of_smul_regular _
        (smul_right_injective ℝ (Nat.cast_ne_zero.mpr (by positivity))), Polynomial.natDegree_X_pow]
      omega
    · dsimp [polyWeightedSecondDeriv, eigenvalD]
      rw [Polynomial.derivative_X_pow, Polynomial.derivative_C_mul_X_pow,
        show r + 2 - 1 = r + 1 by omega, show r + 1 - 1 = r by omega]; ext k
      rw [show (Polynomial.X : ℝ[X]) * (1 - Polynomial.X) = Polynomial.X - Polynomial.X ^ 2 by ring,
        sub_mul, show (Polynomial.X : ℝ[X]) *
          (Polynomial.C (((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) * Polynomial.X ^ r) =
          Polynomial.monomial (r + 1) (((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_succ']; ring,
        show (Polynomial.X : ℝ[X]) ^ 2 *
          (Polynomial.C (((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) * Polynomial.X ^ r) =
          Polynomial.monomial (r + 2) (((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) by
          rw [← Polynomial.C_mul_X_pow_eq_monomial, show r + 2 = 2 + r by omega, pow_add]; ring,
        Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add,
        Polynomial.coeff_monomial, Finsupp.single_apply, Nat.cast_mul]
      split_ifs <;> (try omega) <;> push_cast <;> ring

private lemma polyWeightedSecondDeriv_leading_coeff (W : ℝ[X]) :
    (polyWeightedSecondDeriv W).coeff W.natDegree =
      eigenvalD W.natDegree * W.coeff W.natDegree := by
  let d := W.natDegree; let W' := W - W.coeff d • Polynomial.X ^ d
  have hQ_deg : (polyWeightedSecondDeriv W').coeff d = 0 := by
    by_cases he0 : W' = 0
    · rw [he0, map_zero, Polynomial.coeff_zero]
    have hW'_lt : W'.natDegree < d := lt_of_le_of_ne ((Polynomial.natDegree_sub_le _ _).trans
      (max_le le_rfl ((Polynomial.natDegree_smul_le _ _).trans (Polynomial.natDegree_X_pow_le _))))
      (fun heq ↦ by
        have hnz := Polynomial.leadingCoeff_ne_zero.mpr he0
        rw [Polynomial.leadingCoeff, heq] at hnz; simp [W'] at hnz)
    by_cases hW'_le1 : W'.natDegree ≤ 1
    · dsimp [polyWeightedSecondDeriv]
      have hd1 : (Polynomial.derivative W').natDegree = 0 :=
        Nat.le_zero.mp ((Polynomial.natDegree_derivative_le _).trans (by omega))
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd1, Polynomial.derivative_C,
        mul_zero, Polynomial.coeff_zero]
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_; dsimp [polyWeightedSecondDeriv]
    have hd2 : (Polynomial.derivative (Polynomial.derivative W')).natDegree ≤ W'.natDegree - 2 :=
      (Polynomial.natDegree_derivative_le _).trans
        (Nat.sub_le_sub_right (Polynomial.natDegree_derivative_le _) 1)
    have hx2 : (Polynomial.X * (1 - Polynomial.X) : ℝ[X]).natDegree ≤ 2 := by compute_degree!
    have := (Polynomial.natDegree_mul_le (p := Polynomial.X * (1 - Polynomial.X))
      (q := Polynomial.derivative (Polynomial.derivative W'))).trans (Nat.add_le_add hx2 hd2)
    omega
  have hW_eq : W.coeff d • Polynomial.X ^ d + W' = W := by dsimp [W']; abel
  have hcoeff_split : (polyWeightedSecondDeriv W).coeff d =
      W.coeff d * (polyWeightedSecondDeriv (Polynomial.X ^ d)).coeff d +
        (polyWeightedSecondDeriv W').coeff d := by
    conv_lhs => rw [← hW_eq, map_add, map_smul]
    simp [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]
  rw [hcoeff_split, hQ_deg, add_zero]
  obtain ⟨Q, hQge, hQeq⟩ := polyWeightedSecondDeriv_X_pow d
  rw [hQeq, Polynomial.coeff_add, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_self, mul_one, hQge d le_rfl, add_zero]; ring

private lemma exists_poly_eigenvector (r : ℕ) :
    ∃ E : ℝ[X], E.natDegree = r ∧ E.coeff r = 1 ∧
      polyWeightedSecondDeriv E = eigenvalD r • E := by
  rcases r with _ | _ | r
  · exact ⟨1, Polynomial.natDegree_one, by simp, by simp [polyWeightedSecondDeriv, eigenvalD]⟩
  · exact ⟨Polynomial.X, Polynomial.natDegree_X, by simp,
      by simp [polyWeightedSecondDeriv, eigenvalD]⟩
  have hsolve : ∀ s : ℕ, s < r + 2 → ∀ Q : ℝ[X], Q.natDegree ≤ s →
      ∃ R : ℝ[X], R.natDegree ≤ s ∧ polyWeightedSecondDeriv R - eigenvalD (r + 2) • R = Q := by
    intro s; induction s with
    | zero =>
      intro _ Q hQ
      have hμ : eigenvalD (r + 2) ≠ 0 := by
        dsimp [eigenvalD]; exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by positivity))
      refine ⟨Polynomial.C (-Q.coeff 0 / eigenvalD (r + 2)), (Polynomial.natDegree_C _).le, ?_⟩
      ext k; rw [Polynomial.eq_C_of_natDegree_le_zero hQ]; dsimp [polyWeightedSecondDeriv]
      simp only [Polynomial.derivative_C, Polynomial.derivative_zero, mul_zero,
        Polynomial.coeff_zero, Polynomial.coeff_C]
      split_ifs with hk0
      · subst hk0; field_simp; ring
      · simp
    | succ s ih =>
      intro hsr Q hQ; let a := Q.coeff (s + 1)
      have hμ_ne : eigenvalD (s + 1) - eigenvalD (r + 2) ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ by have := eigenvalD_injective (by omega) (by omega) h; omega
      let Rtop : ℝ[X] := (a / (eigenvalD (s + 1) - eigenvalD (r + 2))) • Polynomial.X ^ (s + 1)
      obtain ⟨Q0, hQ0_ge, hQ0_eq⟩ := polyWeightedSecondDeriv_X_pow (s + 1)
      let Q' := Q - (polyWeightedSecondDeriv Rtop - eigenvalD (r + 2) • Rtop)
      have hQ'_deg : Q'.natDegree ≤ s := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
        dsimp [Q', Rtop]; rw [map_smul, hQ0_eq]
        simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_add,
          Polynomial.coeff_X_pow, hQ0_ge m (Nat.succ_le_of_lt hm)]
        by_cases hms : m = s + 1
        · rw [hms]; simp only [↓reduceIte, mul_one, add_zero]; dsimp [a]; field_simp; ring
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ (by omega))]; simp [hms]
      obtain ⟨Rlow, hRlow_deg, hRlow_eq⟩ := ih (by omega) Q' hQ'_deg
      exact ⟨Rtop + Rlow, (Polynomial.natDegree_add_le Rtop Rlow).trans
        (max_le ((Polynomial.natDegree_smul_le _ _).trans (Polynomial.natDegree_X_pow_le _))
          (hRlow_deg.trans (Nat.le_succ s))), by
        rw [map_add, smul_add, add_sub_add_comm, hRlow_eq]; dsimp [Q']; abel⟩
  obtain ⟨Q, hQge, hQeq⟩ := polyWeightedSecondDeriv_X_pow (r + 2)
  obtain ⟨R, hRdeg, hReq⟩ := hsolve (r + 1) (by omega) Q
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ hQge k (by omega))
  refine ⟨Polynomial.X ^ (r + 2) - R, ?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_X_pow]; omega), Polynomial.natDegree_X_pow]
  · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < r + 2), sub_zero]
  · rw [map_sub, smul_sub, hQeq, sub_eq_iff_eq_add, sub_eq_iff_eq_add.mp hReq]; abel

private lemma contDiff_poly_eval (P : ℝ[X]) : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ P.eval x) := by
  rw [show (fun x : ℝ ↦ P.eval x) = fun x : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1),
      P.coeff i * x ^ i from funext fun x ↦ P.eval_eq_sum_range x]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

private lemma deriv_poly_eval (P : ℝ[X]) (x : ℝ) :
    deriv (fun t : ℝ ↦ P.eval t) x = P.derivative.eval x := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [show (fun t : ℝ ↦ (p + q).eval t) = (fun t ↦ p.eval t) + (fun t ↦ q.eval t) by ext t; simp,
      deriv_add ((contDiff_poly_eval p).differentiable (by simp) x)
        ((contDiff_poly_eval q).differentiable (by simp) x), ihp, ihq, Polynomial.derivative_add,
      Polynomial.eval_add]
  | monomial n a =>
    rw [show (fun t : ℝ ↦ (Polynomial.monomial n a).eval t) = fun t ↦ a * t ^ n by ext t; simp,
      deriv_const_mul _ ((hasDerivAt_pow n x).differentiableAt), (hasDerivAt_pow n x).deriv,
      Polynomial.derivative_monomial, Polynomial.eval_monomial]
    cases n with | zero => simp | succ n => push_cast; ring

private lemma polyGoodmanSharmaOp_comm_polyWeightedSecondDeriv {n : ℕ} (hn : 2 ≤ n) (P : ℝ[X]) :
    polyWeightedSecondDeriv (polyGoodmanSharmaOp n P) =
      polyGoodmanSharmaOp n (polyWeightedSecondDeriv P) := by
  have hp := contDiff_poly_eval P
  have hW2 := restrictUnit_inWeightedSobolevW2Zero_of_contDiff hp; dsimp only at hW2
  rw [show ContinuousMap.mk (unitInterval.domRestrict (fun x : ℝ ↦ P.eval x))
      hp.continuous.continuousOn.domRestrict = restrictPoly P from by
    ext x; rfl] at hW2
  have ha := proposition_2_2_a hn hW2.1
  have hEval2 : ∀ (Q : ℝ[X]) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1),
      weightedSecondDeriv (restrictPoly Q) t = (polyWeightedSecondDeriv Q).eval t := fun Q t ht ↦ by
    have heq_on : Set.EqOn (evalUnit (restrictPoly Q)) (fun s : ℝ ↦ Q.eval s) (Set.Ioo (0 : ℝ) 1) :=
      fun s hs ↦ evalUnit_of_mem (restrictPoly Q) (Ioo_subset_Icc_self hs)
    rw [weightedSecondDeriv_of_mem_Ioo _ ht, jacobiWeight_def,
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) heq_on).iteratedDeriv_eq 2,
      iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun s : ℝ ↦ Q.eval s) = fun s : ℝ ↦ Q.derivative.eval s from
        funext (deriv_poly_eval _), deriv_poly_eval]
    dsimp [polyWeightedSecondDeriv]; simp [Polynomial.eval_mul, Polynomial.eval_sub]
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (fun x hx ↦ ?_)
    (Set.Ioo_infinite zero_lt_one))
  have h1 : (polyWeightedSecondDeriv (polyGoodmanSharmaOp n P)).eval x =
      weightedSecondDeriv (goodmanSharmaOp n (restrictPoly P)) x := by
    rw [goodmanSharmaOp_restrictPoly, hEval2 _ hx]
  have h2 : (polyGoodmanSharmaOp n (polyWeightedSecondDeriv P)).eval x =
      evalUnit (goodmanSharmaOpFun n (weightedSecondDeriv (restrictPoly P))) x := by
    rw [evalUnit_of_mem _ (Ioo_subset_Icc_self hx),
      show (polyGoodmanSharmaOp n (polyWeightedSecondDeriv P)).eval x =
        goodmanSharmaOp n (restrictPoly (polyWeightedSecondDeriv P))
          ⟨x, Ioo_subset_Icc_self hx⟩ from by rw [goodmanSharmaOp_restrictPoly]; rfl,
      ← goodmanSharmaOpFun_evalUnit]
    congr 1; ext y; simp only [goodmanSharmaOpFun_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; simp only [goodmanSharmaCoeffFun_def]
    split_ifs with hk0 hkn
    · simp [restrictPoly, polyWeightedSecondDeriv]
    · simp [restrictPoly, polyWeightedSecondDeriv]
    · congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      rcases ht.1.eq_or_lt with rfl | ht0; · simp [restrictPoly, polyWeightedSecondDeriv]
      rcases ht.2.eq_or_lt with rfl | ht1; · simp [restrictPoly, polyWeightedSecondDeriv]
      rw [evalUnit_of_mem _ (Ioo_subset_Icc_self ⟨ht0, ht1⟩), hEval2 P ⟨ht0, ht1⟩]; rfl
  exact h1.trans ((congr_fun ha x).trans h2.symm)

private lemma polyGoodmanSharmaOp_comm {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (P : ℝ[X]) :
    polyGoodmanSharmaOp m (polyGoodmanSharmaOp n P) =
      polyGoodmanSharmaOp n (polyGoodmanSharmaOp m P) := by
  have hcomm_Er : ∀ r : ℕ, ∃ E : ℝ[X], E.natDegree = r ∧ E.coeff r = 1 ∧
      polyGoodmanSharmaOp m (polyGoodmanSharmaOp n E) =
        polyGoodmanSharmaOp n (polyGoodmanSharmaOp m E) := by
    intro r; rcases r with _ | _ | r
    · have hfix : ∀ (k : ℕ) (hk : 2 ≤ k), polyGoodmanSharmaOp k 1 = 1 := fun k hk ↦
        Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (fun x hx ↦ by
          have h1 := DFunLike.congr_fun (goodmanSharmaOp_one (by omega : 1 ≤ k))
            ⟨x, Ioo_subset_Icc_self hx⟩
          rw [show (1 : C(unitInterval, ℝ)) = restrictPoly 1 from by ext t; simp [restrictPoly],
            goodmanSharmaOp_restrictPoly] at h1; simpa [restrictPoly] using h1)
          (Set.Ioo_infinite zero_lt_one))
      exact ⟨1, Polynomial.natDegree_one, by simp, by rw [hfix n hn, hfix m hm, hfix n hn]⟩
    · have hfix : ∀ (k : ℕ) (hk : 2 ≤ k), polyGoodmanSharmaOp k Polynomial.X = Polynomial.X :=
        fun k hk ↦ Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono (fun x hx ↦ by
          have h1 := DFunLike.congr_fun (goodmanSharmaOp_id (by omega : 1 ≤ k))
            ⟨x, Ioo_subset_Icc_self hx⟩
          rw [show ContinuousMap.restrict unitInterval (.id ℝ) = restrictPoly Polynomial.X from by
            ext t; simp [restrictPoly], goodmanSharmaOp_restrictPoly] at h1
          simpa [restrictPoly] using h1) (Set.Ioo_infinite zero_lt_one))
      exact ⟨Polynomial.X, Polynomial.natDegree_X, by simp, by rw [hfix n hn, hfix m hm, hfix n hn]⟩
    · obtain ⟨Er, hdeg, hcoeff, hEr_eig⟩ := exists_poly_eigenvector (r + 2)
      have heig_of : ∀ (k : ℕ) (hk : 2 ≤ k), ∃ c : ℝ, polyGoodmanSharmaOp k Er = c • Er := by
        intro k hk; let W := polyGoodmanSharmaOp k Er; let c := W.coeff (r + 2); let Z := W - c • Er
        have hW_eig : polyWeightedSecondDeriv W = eigenvalD (r + 2) • W := by
          dsimp [W]; rw [polyGoodmanSharmaOp_comm_polyWeightedSecondDeriv hk Er, hEr_eig, map_smul]
        have hZ_eig : polyWeightedSecondDeriv Z = eigenvalD (r + 2) • Z := by
          dsimp [Z]; rw [map_sub, map_smul, hW_eig, hEr_eig, smul_sub,
            smul_comm c (eigenvalD (r + 2)) Er]
        have hZ_zero : Z = 0 := by
          by_contra hZ_ne
          have hlead := polyWeightedSecondDeriv_leading_coeff Z
          rw [hZ_eig, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul] at hlead
          have heig_eq : eigenvalD Z.natDegree = eigenvalD (r + 2) :=
            (mul_right_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hZ_ne) hlead).symm
          have hZ_ge1 : 1 ≤ Z.natDegree := by
            by_contra hlt0
            have hnat0 : Z.natDegree * (Z.natDegree - 1) = (r + 2) * (r + 2 - 1) := by
              exact_mod_cast neg_inj.mp heig_eq
            rw [show Z.natDegree = 0 by omega] at hnat0; simp at hnat0
          exact Polynomial.leadingCoeff_ne_zero.mpr hZ_ne (by
            rw [Polynomial.leadingCoeff, eigenvalD_injective hZ_ge1 (by omega) heig_eq]
            simp [Z, c, hcoeff])
        exact ⟨c, sub_eq_zero.mp hZ_zero⟩
      obtain ⟨cn, hcn⟩ := heig_of n hn; obtain ⟨cm, hcm⟩ := heig_of m hm
      exact ⟨Er, hdeg, hcoeff, by
        rw [hcn, map_smul, hcm, map_smul, hcn, smul_smul, smul_smul, mul_comm]⟩
  suffices hdeg_ind : ∀ d : ℕ, ∀ Q : ℝ[X], Q.natDegree ≤ d →
      polyGoodmanSharmaOp m (polyGoodmanSharmaOp n Q) =
        polyGoodmanSharmaOp n (polyGoodmanSharmaOp m Q) from hdeg_ind P.natDegree P le_rfl
  intro d; induction d with
  | zero =>
    intro Q hQ; obtain ⟨E0, hE0_deg, hE0_coeff, hE0⟩ := hcomm_Er 0
    have hE0_C : E0 = 1 := by
      have h1 := Polynomial.eq_C_of_natDegree_eq_zero hE0_deg
      rw [h1, Polynomial.coeff_C_zero] at hE0_coeff; simpa [hE0_coeff] using h1
    rw [hE0_C] at hE0
    rw [show Q = Q.coeff 0 • (1 : ℝ[X]) by
      simpa [Polynomial.smul_eq_C_mul] using Polynomial.eq_C_of_natDegree_le_zero hQ,
      map_smul, map_smul, map_smul, map_smul, hE0]
  | succ d ih =>
    intro Q hQ; obtain ⟨Ed, hEd_deg, hEd_coeff, hEd_comm⟩ := hcomm_Er (d + 1)
    let a := Q.coeff (d + 1); let Q' := Q - a • Ed
    have hQ'_deg : Q'.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      rw [show Q' = Q - a • Ed from rfl, Polynomial.coeff_sub, Polynomial.smul_eq_C_mul,
        Polynomial.coeff_C_mul]
      by_cases hkd : k = d + 1
      · rw [hkd, hEd_coeff]; dsimp [a]; ring
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ (by omega)),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_eq_of_lt hEd_deg (by omega))]; ring
    rw [show Q = a • Ed + Q' by dsimp [Q']; abel, map_add, map_add, map_add, map_add,
      map_smul, map_smul, map_smul, map_smul, hEd_comm, ih Q' hQ'_deg]

private lemma goodmanSharmaOp_comm_one {n : ℕ} (hn : 1 ≤ n) (f : C(unitInterval, ℝ)) :
    goodmanSharmaOp 1 (goodmanSharmaOp n f) = goodmanSharmaOp n (goodmanSharmaOp 1 f) := by
  have h1_lin : ∀ g : C(unitInterval, ℝ), goodmanSharmaOp 1 g =
      g 0 • (1 : C(unitInterval, ℝ)) +
        (g 1 - g 0) • ContinuousMap.restrict unitInterval (.id ℝ) := by
    intro g; ext x; rw [goodmanSharmaOp_apply, Finset.sum_range_succ, Finset.sum_range_one,
      bernsteinBasis_ofNat, bernsteinBasis_ofNat]
    simp only [goodmanSharmaCoeff_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero,
      Nat.sub_zero, pow_one, goodmanSharmaCoeff_self one_ne_zero, Nat.choose_self, Nat.sub_self,
      mul_one, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      ContinuousMap.restrict_apply, ContinuousMap.id_apply, smul_eq_mul]; ring
  have hU0 : goodmanSharmaOp n f 0 = f 0 := by
    rw [goodmanSharmaOp_apply,
      Finset.sum_eq_single 0 (fun _ _ hb ↦ by simp [bernsteinBasis_zero_eval, hb])
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
    simp [bernsteinBasis_zero_eval]
  have hU1 : goodmanSharmaOp n f 1 = f 1 := by
    rw [goodmanSharmaOp_apply, Finset.sum_eq_single n
      (fun b _ hb ↦ by simp [bernsteinBasis_one_eval, show (b : ℤ) ≠ (n : ℤ) by omega])
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
    simp [bernsteinBasis_one_eval, Nat.ne_of_gt hn]
  rw [h1_lin (goodmanSharmaOp n f), hU0, hU1, h1_lin f, goodmanSharmaOp_add, goodmanSharmaOp_smul,
    goodmanSharmaOp_smul, goodmanSharmaOp_one hn, goodmanSharmaOp_id hn]

private lemma continuous_goodmanSharmaOp {k : ℕ} (hk : 1 ≤ k) : Continuous (goodmanSharmaOp k) :=
  AddMonoidHomClass.continuous_of_bound
    ({ toFun := goodmanSharmaOp k, map_zero' := goodmanSharmaOp_zero k,
       map_add' := goodmanSharmaOp_add k } : C(unitInterval, ℝ) →+ C(unitInterval, ℝ)) 1
    fun g ↦ (norm_goodmanSharmaOp_le hk g).trans_eq (one_mul _).symm

/-- Commutativity $U_m U_n f = U_n U_m f$ for all $m, n \ge 1$ and $f \in C([0, 1])$. -/
theorem goodmanSharmaOp_comm {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (f : C(unitInterval, ℝ)) :
    goodmanSharmaOp m (goodmanSharmaOp n f) = goodmanSharmaOp n (goodmanSharmaOp m f) := by
  by_cases hm1 : m = 1; · subst hm1; exact goodmanSharmaOp_comm_one hn f
  by_cases hn1 : n = 1; · subst hn1; exact (goodmanSharmaOp_comm_one hm f).symm
  have hcomm_poly : ∀ r : ℕ,
      goodmanSharmaOp m (goodmanSharmaOp n (goodmanSharmaOp (r + 1) f)) =
        goodmanSharmaOp n (goodmanSharmaOp m (goodmanSharmaOp (r + 1) f)) := fun r ↦ by
    rw [goodmanSharmaOp_eq_restrictPoly_coeffs (r + 1) f, goodmanSharmaOp_restrictPoly n,
      goodmanSharmaOp_restrictPoly m, goodmanSharmaOp_restrictPoly m,
      goodmanSharmaOp_restrictPoly n, polyGoodmanSharmaOp_comm (by omega) (by omega)]
  have ht := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_goodmanSharmaOp f)
  exact tendsto_nhds_unique
    (((continuous_goodmanSharmaOp hm).comp
      (continuous_goodmanSharmaOp hn)).continuousAt.tendsto.comp ht)
    ((((continuous_goodmanSharmaOp hn).comp
      (continuous_goodmanSharmaOp hm)).continuousAt.tendsto.comp ht).congr
      fun r ↦ (hcomm_poly r).symm)

/-! ### Proposition 2.2 (b)--(g), $W^2(\varphi)$ Rate Eq. (2.6), and Linearity -/

/-- Additivity of `modifiedGoodmanSharmaOp` on `C(unitInterval, ℝ)`. -/
theorem modifiedGoodmanSharmaOp_add (n : ℕ) (f g : C(unitInterval, ℝ)) :
    modifiedGoodmanSharmaOp n (f + g) =
      modifiedGoodmanSharmaOp n f + modifiedGoodmanSharmaOp n g := by
  ext x; simp only [modifiedGoodmanSharmaOp_apply, ContinuousMap.add_apply,
    ← Finset.sum_add_distrib, ← add_mul, goodmanSharmaCoeff_add]

/-- Subtractivity of `modifiedGoodmanSharmaOp` on `C(unitInterval, ℝ)`. -/
theorem modifiedGoodmanSharmaOp_sub (n : ℕ) (f g : C(unitInterval, ℝ)) :
    modifiedGoodmanSharmaOp n (f - g) =
      modifiedGoodmanSharmaOp n f - modifiedGoodmanSharmaOp n g := by
  ext x; simp only [modifiedGoodmanSharmaOp_apply, ContinuousMap.sub_apply,
    ← Finset.sum_sub_distrib, ← sub_mul, goodmanSharmaCoeff_sub]

/-- Scalar homogeneity of `modifiedGoodmanSharmaOp` on `C(unitInterval, ℝ)`. -/
theorem modifiedGoodmanSharmaOp_smul (n : ℕ) (c : ℝ) (f : C(unitInterval, ℝ)) :
    modifiedGoodmanSharmaOp n (c • f) = c • modifiedGoodmanSharmaOp n f := by
  ext x; simp only [modifiedGoodmanSharmaOp_apply, ContinuousMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, goodmanSharmaCoeff_smul, mul_assoc]

/-- Vanishing of `modifiedGoodmanSharmaOp n 0`. -/
@[simp]
theorem modifiedGoodmanSharmaOp_zero (n : ℕ) : modifiedGoodmanSharmaOp n 0 = 0 := by
  simpa using modifiedGoodmanSharmaOp_smul n 0 0

private lemma modifiedGoodmanSharmaOpFun_apply_eq_sub (n : ℕ) (h : ℝ → ℝ) (x : unitInterval) :
    modifiedGoodmanSharmaOpFun n h x =
      goodmanSharmaOpFun n h x -
        (1 / (n : ℝ)) * weightedSecondDeriv (goodmanSharmaOpFun n h) (x : ℝ) := by
  rcases x.2.1.eq_or_lt with hx0 | hx0
  · have hx_eq : x = 0 := Subtype.ext hx0.symm; subst hx_eq
    simp [modifiedGoodmanSharmaOpFun_apply, modifiedBernsteinBasis_def, goodmanSharmaOpFun_apply]
  rcases x.2.2.eq_or_lt with hx1 | hx1
  · have hx_eq : x = 1 := Subtype.ext hx1; subst hx_eq
    simp [modifiedGoodmanSharmaOpFun_apply, modifiedBernsteinBasis_def, goodmanSharmaOpFun_apply]
  have hxIoo : (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
  rw [modifiedGoodmanSharmaOpFun_apply, goodmanSharmaOpFun_apply,
    weightedSecondDeriv_of_mem_Ioo _ hxIoo]
  have hEq : Set.EqOn (evalUnit (goodmanSharmaOpFun n h))
      (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        goodmanSharmaCoeffFun n k h * bernsteinBasis n (k : ℤ) t) (Set.Ioo (0 : ℝ) 1) :=
    fun t ht ↦ evalUnit_of_mem _ (Ioo_subset_Icc_self ht)
  rw [(Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxIoo) hEq).iteratedDeriv_eq 2,
    iteratedDeriv_two_sum (Finset.range (n + 1)) (fun k ↦ goodmanSharmaCoeffFun n k h)
      (fun k ↦ bernsteinBasis n (k : ℤ)) (fun k _ ↦ contDiff_bernsteinBasis n (k : ℤ)) (x : ℝ),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [modifiedBernsteinBasis_def, weightedSecondDerivFun_of_mem_Ioo _ hxIoo]; ring

/-- Unconditional relation $\widetilde{U}_n f(x) = U_n f(x) - \frac{1}{n} \widetilde{D}(U_n f)(x)$
for all $n \in \mathbb{N}$, $f \in C([0, 1])$, and $x \in [0, 1]$. -/
theorem modifiedGoodmanSharmaOp_apply_eq_sub (n : ℕ) (f : C(unitInterval, ℝ))
    (x : unitInterval) :
    modifiedGoodmanSharmaOp n f x =
      goodmanSharmaOp n f x -
        (1 / (n : ℝ)) * weightedSecondDeriv (goodmanSharmaOp n f) (x : ℝ) := by
  simpa using modifiedGoodmanSharmaOpFun_apply_eq_sub n (evalUnit f) x

/-- **Proposition 2.2 (b)**: $\widetilde{U}_n f = U_n f - \frac{1}{n} U_n \widetilde{D} f$
for $f \in W^2_0(\varphi)[0, 1]$ and $n \ge 2$ (`main.tex` Proposition 2.2). -/
theorem proposition_2_2_b {n : ℕ} (hn : 2 ≤ n) {f : C(unitInterval, ℝ)}
    (hf : InWeightedSobolevW2Zero f) :
    modifiedGoodmanSharmaOp n f =
      goodmanSharmaOp n f - (1 / (n : ℝ)) • goodmanSharmaOpFun n (weightedSecondDeriv f) := by
  ext x; rw [modifiedGoodmanSharmaOp_apply_eq_sub n f x, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, smul_eq_mul, proposition_2_2_a_apply hn hf x]

/-- **Proposition 2.2 (b)** (combined integrand form):
$\widetilde{U}_n f = U_n(f - \frac{1}{n} \widetilde{D} f)$ for $f \in W^2_0(\varphi)[0, 1]$
and $n \ge 2$ (`main.tex` Proposition 2.2). -/
theorem proposition_2_2_b_combined {n : ℕ} (hn : 2 ≤ n) {f : C(unitInterval, ℝ)}
    (hf : InWeightedSobolevW2Zero f) :
    modifiedGoodmanSharmaOp n f =
      goodmanSharmaOpFun n (fun t ↦ evalUnit f t - (1 / (n : ℝ)) * weightedSecondDeriv f t) := by
  rw [proposition_2_2_b hn hf]; ext x
  rw [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
    ← goodmanSharmaOpFun_evalUnit, goodmanSharmaOpFun_apply, goodmanSharmaOpFun_apply,
    goodmanSharmaOpFun_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, ← sub_mul]; congr 1; simp only [goodmanSharmaCoeffFun_def]
  split_ifs with hk0 hkn
  · ring
  · ring
  · have hi2 : IntervalIntegrable (fun t : ℝ ↦ (1 / (n : ℝ)) *
        (bernsteinBasis (n - 2) ((k : ℤ) - 1) t * weightedSecondDeriv f t)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
        (integrableOn_bernstein_mul_weightedSecondDeriv hf.1) |>.const_mul _
    rw [show (fun t : ℝ ↦ bernsteinBasis (n - 2) ((k : ℤ) - 1) t *
          (evalUnit f t - (1 / (n : ℝ)) * weightedSecondDeriv f t)) =
        fun t : ℝ ↦ bernsteinBasis (n - 2) ((k : ℤ) - 1) t * evalUnit f t -
          (1 / (n : ℝ)) * (bernsteinBasis (n - 2) ((k : ℤ) - 1) t * weightedSecondDeriv f t) from by
        ext t; ring,
      intervalIntegral.integral_sub (intervalIntegrable_bernstein_mul_evalUnit _ _ f) hi2,
      intervalIntegral.integral_const_mul]; ring

private noncomputable def weightedSecondDerivGoodmanSharma (n : ℕ) (f : C(unitInterval, ℝ)) :
    C(unitInterval, ℝ) :=
  ⟨unitInterval.domRestrict (weightedSecondDeriv (goodmanSharmaOp n f)),
    (goodmanSharmaOp_inWeightedSobolevW2Zero n f).2.1.domRestrict⟩

@[simp]
private lemma weightedSecondDerivGoodmanSharma_apply (n : ℕ) (f : C(unitInterval, ℝ))
    (x : unitInterval) :
    weightedSecondDerivGoodmanSharma n f x =
      weightedSecondDeriv (goodmanSharmaOp n f) (x : ℝ) := rfl

private lemma goodmanSharmaOpFun_weightedSecondDeriv_eq {n : ℕ} (hn : 2 ≤ n)
    {f : C(unitInterval, ℝ)} (hf : InWeightedSobolevW2Zero f) :
    goodmanSharmaOpFun n (weightedSecondDeriv f) = weightedSecondDerivGoodmanSharma n f := by
  ext x; exact (proposition_2_2_a_apply hn hf x).symm

private lemma goodmanSharmaOpFun_weightedSecondDeriv_goodmanSharmaOp (m n : ℕ)
    (f : C(unitInterval, ℝ)) :
    goodmanSharmaOpFun m (weightedSecondDeriv (goodmanSharmaOp n f)) =
      goodmanSharmaOp m (weightedSecondDerivGoodmanSharma n f) := by
  ext x; simp only [goodmanSharmaOpFun_apply, goodmanSharmaOp_apply, goodmanSharmaCoeffFun_def,
    goodmanSharmaCoeff_def, weightedSecondDerivGoodmanSharma_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
  split_ifs with hk0 hkn
  · rfl
  · rfl
  · congr 1; refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht; rw [evalUnit_of_mem _ ht]; rfl

/-- **Proposition 2.2 (c)**: $\widetilde{D} \widetilde{U}_n f = \widetilde{U}_n \widetilde{D} f$
for $f \in W^2_0(\varphi)[0, 1]$ and $n \ge 2$ (`main.tex` Proposition 2.2). -/
theorem proposition_2_2_c {n : ℕ} (hn : 2 ≤ n) {f : C(unitInterval, ℝ)}
    (hf : InWeightedSobolevW2Zero f) :
    weightedSecondDeriv (modifiedGoodmanSharmaOp n f) =
      evalUnit (modifiedGoodmanSharmaOpFun n (weightedSecondDeriv f)) := by
  ext x; by_cases hx : x ∈ unitInterval
  · rw [evalUnit_of_mem _ hx]
    rcases hx.1.eq_or_lt with hx0 | hx0
    · subst hx0; simp only [weightedSecondDeriv_zero, modifiedGoodmanSharmaOpFun_apply,
        modifiedBernsteinBasis_def, weightedSecondDerivFun_zero, mul_zero, sub_zero,
        bernsteinBasis_zero_eval]
      rw [Finset.sum_eq_single 0 (fun _ _ hb ↦ by simp [hb])
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]; simp
    rcases hx.2.eq_or_lt with hx1 | hx1
    · subst hx1; simp only [weightedSecondDeriv_one, modifiedGoodmanSharmaOpFun_apply,
        modifiedBernsteinBasis_def, weightedSecondDerivFun_one, mul_zero, sub_zero,
        bernsteinBasis_one_eval]
      rw [Finset.sum_eq_single n (fun j _ hb ↦ by simp [show (j : ℤ) ≠ (n : ℤ) by omega])
        (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
      simp [Nat.ne_of_gt (by omega : 0 < n)]
    · have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
      have ha_eq := goodmanSharmaOpFun_weightedSecondDeriv_eq hn hf
      rw [proposition_2_2_b hn hf, ha_eq, weightedSecondDeriv_def]
      let p : ℝ → ℝ := fun s : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        goodmanSharmaCoeff n k f * bernsteinBasis n (k : ℤ) s
      have hp : ContDiff ℝ (⊤ : ℕ∞) p :=
        ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_bernsteinBasis n (k : ℤ))
      have hc1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ContDiffAt ℝ 2 (evalUnit (goodmanSharmaOp n f)) t :=
        fun t ht ↦ (hp.of_le (by simp)).contDiffAt.congr_of_eventuallyEq
          (by filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
              rw [evalUnit_of_mem _ (Ioo_subset_Icc_self hs), goodmanSharmaOp_apply])
      have hc2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          ContDiffAt ℝ 2 (evalUnit (weightedSecondDerivGoodmanSharma n f)) t := fun t ht ↦ by
        have heq_on : Set.EqOn (evalUnit (goodmanSharmaOp n f)) p (Set.Ioo (0 : ℝ) 1) :=
          fun u hu ↦ (evalUnit_of_mem _ (Ioo_subset_Icc_self hu)).trans
            (goodmanSharmaOp_apply n f ⟨u, Ioo_subset_Icc_self hu⟩)
        refine (((contDiff_id.mul (contDiff_const (c := (1 : ℝ)).sub contDiff_id)).mul
          (contDiff_iteratedDeriv_two hp)).of_le (by simp)).contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        rw [evalUnit_of_mem _ (Ioo_subset_Icc_self hs), weightedSecondDerivGoodmanSharma_apply,
          weightedSecondDeriv_of_mem_Ioo _ hs,
          (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) heq_on).iteratedDeriv_eq 2,
          jacobiWeight_def]; rfl
      have heval_sub : Set.EqOn (evalUnit (goodmanSharmaOp n f -
            (1 / (n : ℝ)) • weightedSecondDerivGoodmanSharma n f))
          (fun t ↦ evalUnit (goodmanSharmaOp n f) t -
            (1 / (n : ℝ)) * evalUnit (weightedSecondDerivGoodmanSharma n f) t)
          (Set.Ioo (0 : ℝ) 1) := fun t ht ↦ by
        simp [evalUnit_of_mem _ (Ioo_subset_Icc_self ht)]
      have hc2_scaled : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          ContDiffAt ℝ 2 (fun s ↦ (1 / (n : ℝ)) *
            evalUnit (weightedSecondDerivGoodmanSharma n f) s) t :=
        fun t ht ↦ (contDiffAt_const (c := (1 / (n : ℝ)))).mul (hc2 t ht)
      have hW_sub := congr_fun (weightedSecondDerivFun_sub hc1 hc2_scaled) x
      have hW_smul := congr_fun (weightedSecondDerivFun_smul (1 / (n : ℝ))
        (fun t ↦ evalUnit (weightedSecondDerivGoodmanSharma n f) t)) x
      rw [weightedSecondDerivFun_congr_Ioo heval_sub]
      rw [hW_sub, hW_smul,
        show weightedSecondDerivFun (evalUnit (goodmanSharmaOp n f)) x =
            goodmanSharmaOpFun n (weightedSecondDeriv f) ⟨x, hx⟩ by
          rw [← weightedSecondDeriv_def, proposition_2_2_a_apply hn hf ⟨x, hx⟩],
        show weightedSecondDerivFun (evalUnit (weightedSecondDerivGoodmanSharma n f)) x =
            weightedSecondDeriv (goodmanSharmaOpFun n (weightedSecondDeriv f)) x by
          rw [← ha_eq, ← weightedSecondDeriv_def],
        modifiedGoodmanSharmaOpFun_apply_eq_sub n _ ⟨x, hx⟩]
  · rw [weightedSecondDeriv_def,
      weightedSecondDerivFun_of_notMem_Ioo _ (fun h ↦ hx (Ioo_subset_Icc_self h)),
      evalUnit_def, dite_eq_right_iff.mpr (fun h ↦ absurd h hx)]

/-- **Proposition 2.2 (d)**: $U_n \widetilde{U}_n f = \widetilde{U}_n U_n f$ for
$f \in W^2_0(\varphi)[0, 1]$ and $n \ge 2$ (`main.tex` Proposition 2.2). -/
theorem proposition_2_2_d {n : ℕ} (hn : 2 ≤ n) {f : C(unitInterval, ℝ)}
    (hf : InWeightedSobolevW2Zero f) :
    goodmanSharmaOp n (modifiedGoodmanSharmaOp n f) =
      modifiedGoodmanSharmaOp n (goodmanSharmaOp n f) := by
  rw [proposition_2_2_b hn hf, goodmanSharmaOpFun_weightedSecondDeriv_eq hn hf,
    goodmanSharmaOp_sub, goodmanSharmaOp_smul]; ext x
  rw [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
    modifiedGoodmanSharmaOp_apply_eq_sub n (goodmanSharmaOp n f) x]; congr 2
  have ha2 := proposition_2_2_a_apply hn (goodmanSharmaOp_inWeightedSobolevW2Zero n f).1 x
  rw [goodmanSharmaOpFun_weightedSecondDeriv_goodmanSharmaOp] at ha2; exact ha2.symm

/-- **Proposition 2.2 (e)**: $\widetilde{U}_m \widetilde{U}_n f = \widetilde{U}_n \widetilde{U}_m f$
for $f \in W^2_0(\varphi)[0, 1]$ and $m, n \ge 2$ (`main.tex` Proposition 2.2). -/
theorem proposition_2_2_e {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) {f : C(unitInterval, ℝ)}
    (hf : InWeightedSobolevW2Zero f) :
    modifiedGoodmanSharmaOp m (modifiedGoodmanSharmaOp n f) =
      modifiedGoodmanSharmaOp n (modifiedGoodmanSharmaOp m f) := by
  have hcross : ∀ {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b),
      goodmanSharmaOp a (weightedSecondDerivGoodmanSharma b f) =
        weightedSecondDerivGoodmanSharma a (goodmanSharmaOp b f) := fun {a b} ha hb ↦ by
    ext x; have h1 := proposition_2_2_a_apply ha (goodmanSharmaOp_inWeightedSobolevW2Zero b f).1 x
    rw [goodmanSharmaOpFun_weightedSecondDeriv_goodmanSharmaOp] at h1; exact h1.symm
  have hexpand : ∀ {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b),
      modifiedGoodmanSharmaOp a (modifiedGoodmanSharmaOp b f) =
        goodmanSharmaOp a (goodmanSharmaOp b f) -
          (1 / (b : ℝ)) • weightedSecondDerivGoodmanSharma a (goodmanSharmaOp b f) -
          (1 / (a : ℝ)) • weightedSecondDerivGoodmanSharma a (goodmanSharmaOp b f) +
          ((1 / (a : ℝ)) * (1 / (b : ℝ))) •
            weightedSecondDerivGoodmanSharma a (weightedSecondDerivGoodmanSharma b f) := by
    intro a b ha hb
    rw [proposition_2_2_b hb hf, goodmanSharmaOpFun_weightedSecondDeriv_eq hb hf,
      modifiedGoodmanSharmaOp_sub, modifiedGoodmanSharmaOp_smul]; ext x
    have hc := DFunLike.congr_fun (hcross ha hb) x
    simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul, modifiedGoodmanSharmaOp_apply_eq_sub a _ x,
      weightedSecondDerivGoodmanSharma_apply] at hc ⊢; rw [hc]; ring
  have hsym_cross : weightedSecondDerivGoodmanSharma m (goodmanSharmaOp n f) =
      weightedSecondDerivGoodmanSharma n (goodmanSharmaOp m f) := by
    ext x; simp only [weightedSecondDerivGoodmanSharma_apply]
    rw [goodmanSharmaOp_comm (by omega) (by omega) f]
  have hsym_double : weightedSecondDerivGoodmanSharma m (weightedSecondDerivGoodmanSharma n f) =
      weightedSecondDerivGoodmanSharma n (weightedSecondDerivGoodmanSharma m f) := by
    have h1 : goodmanSharmaOp n (weightedSecondDerivGoodmanSharma m f) =
        goodmanSharmaOp m (weightedSecondDerivGoodmanSharma n f) := by
      rw [hcross hn hm, hcross hm hn, hsym_cross]
    ext x; simp only [weightedSecondDerivGoodmanSharma_apply]; rw [h1]
  rw [hexpand hm hn, hexpand hn hm, goodmanSharmaOp_comm (by omega) (by omega) f,
    hsym_cross, hsym_double]
  ext x; simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    smul_eq_mul]; ring

/-- **Proposition 2.2 (g)**: $\|\widetilde{D} U_n f\|_{L^\infty} \le \|\widetilde{D} f\|_{L^\infty}$
for $f \in W^2(\varphi)[0, 1]$ and $n \ge 2$ (`main.tex` Proposition 2.2). -/
theorem proposition_2_2_g {n : ℕ} (hn : 2 ≤ n) {f : C(unitInterval, ℝ)}
    (hf : InWeightedSobolevW2 f) :
    linftyUnitNorm (weightedSecondDeriv (goodmanSharmaOp n f)) ≤
      linftyUnitNorm (weightedSecondDeriv f) := by
  let M : ℝ := linftyUnitNorm (weightedSecondDeriv f)
  have hM0 : (0 : ℝ) ≤ M := linftyUnitNorm_nonneg _
  refine linftyUnitNorm_le_of_bound hM0 fun x hx ↦ ?_
  rw [weightedSecondDeriv_goodmanSharmaOp_of_mem_W2 hn hf hx]
  have hx_unit : x ∈ unitInterval := Ioo_subset_Icc_self hx
  have hcoeff_bound : ∀ k ∈ Finset.Icc 1 (n - 1),
      |((n : ℝ) - 1) * ∫ t in (0 : ℝ)..1,
        bernsteinBasis (n - 2) ((k : ℤ) - 1) t * weightedSecondDeriv f t| ≤ M := by
    intro k hk; obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
    rw [abs_mul, abs_of_pos hn1_pos]
    have hint_le : |∫ t in (0 : ℝ)..1,
          bernsteinBasis (n - 2) ((k : ℤ) - 1) t * weightedSecondDeriv f t| ≤
        ∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 1) t * M := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
        (((contDiff_bernsteinBasis (n - 2) ((k : ℤ) - 1)).continuous.mul
          continuous_const).intervalIntegrable 0 1)
      rw [← ae_restrict_iff' measurableSet_Ioc]
      have hae_Ioc : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), |weightedSecondDeriv f t| ≤ M := by
        have h := ae_abs_weightedSecondDeriv_le hf
        rwa [← MeasureTheory.Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1))]
      filter_upwards [hae_Ioc, ae_restrict_mem measurableSet_Ioc] with t ht_b ht_m
      have ht_unit : t ∈ unitInterval := Ioc_subset_Icc_self ht_m
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (bernsteinBasis_nonneg ht_unit (n - 2) ((k : ℤ) - 1))]
      exact mul_le_mul_of_nonneg_left ht_b (bernsteinBasis_nonneg ht_unit (n - 2) ((k : ℤ) - 1))
    have hbeta := integral_bernsteinBasis_mul_pow hn hk1 hkn 0
    simp only [Finset.range_zero, Finset.prod_empty, div_one, pow_zero, mul_one] at hbeta
    calc ((n : ℝ) - 1) * |∫ t in (0 : ℝ)..1,
          bernsteinBasis (n - 2) ((k : ℤ) - 1) t * weightedSecondDeriv f t|
        ≤ ((n : ℝ) - 1) * ∫ t in (0 : ℝ)..1, bernsteinBasis (n - 2) ((k : ℤ) - 1) t * M :=
          mul_le_mul_of_nonneg_left hint_le hn1_pos.le
      _ = M := by
          rw [intervalIntegral.integral_mul_const, ← mul_assoc, hbeta, one_mul]
  have hsub_sum : (∑ k ∈ Finset.Icc 1 (n - 1), bernsteinBasis n (k : ℤ) x) ≤
      ∑ k ∈ Finset.range (n + 1), bernsteinBasis n (k : ℤ) x :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
      (fun k _ _ ↦ bernsteinBasis_nonneg hx_unit n (k : ℤ))
  calc |∑ k ∈ Finset.Icc 1 (n - 1), bernsteinBasis n (k : ℤ) x *
        (((n : ℝ) - 1) * ∫ t in (0 : ℝ)..1,
          bernsteinBasis (n - 2) ((k : ℤ) - 1) t * weightedSecondDeriv f t)|
      ≤ (∑ k ∈ Finset.Icc 1 (n - 1), bernsteinBasis n (k : ℤ) x) * M := by
        rw [Finset.sum_mul]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ by
          rw [abs_mul, abs_of_nonneg (bernsteinBasis_nonneg hx_unit n (k : ℤ))]
          exact mul_le_mul_of_nonneg_left (hcoeff_bound k hk)
            (bernsteinBasis_nonneg hx_unit n (k : ℤ)))
    _ ≤ M := (mul_le_mul_of_nonneg_right
        (hsub_sum.trans_eq (bernsteinBasis_sum n x)) hM0).trans_eq (one_mul M)

/-- Parvanov--Popov $W^2(\varphi)[0, 1]$ approximation bound
$\|U_n f - f\| \le \frac{1}{n} \|\widetilde{D} f\|_{L^\infty}$ for $n \ge 1$ and
$f \in W^2(\varphi)[0, 1]$ (Parvanov--Popov 1994, eq. (4.8); `main.tex` Eq. (2.6)). -/
theorem norm_goodmanSharmaOp_sub_le {n : ℕ} (hn : 1 ≤ n) {f : C(unitInterval, ℝ)}
    (hf : InWeightedSobolevW2 f) :
    ‖goodmanSharmaOp n f - f‖ ≤ (1 / (n : ℝ)) * linftyUnitNorm (weightedSecondDeriv f) := by
  let M : ℝ := linftyUnitNorm (weightedSecondDeriv f)
  have hM0 : 0 ≤ M := linftyUnitNorm_nonneg _
  have htele : ∀ r : ℕ, ‖goodmanSharmaOp n f - goodmanSharmaOp (n + r) f‖ ≤ (1 / (n : ℝ)) * M := by
    intro r
    have hsum_eq : goodmanSharmaOp n f - goodmanSharmaOp (n + r) f =
        ∑ j ∈ Finset.range r, (goodmanSharmaOp (n + j) f - goodmanSharmaOp (n + j + 1) f) := by
      induction r with | zero => simp | succ r ih => rw [Finset.sum_range_succ, ← ih]; abel
    have hsum_le : ∑ j ∈ Finset.range r, (1 / (((n + j : ℕ) : ℝ) * (((n + j : ℕ) : ℝ) + 1))) =
        1 / (n : ℝ) - 1 / ((n : ℝ) + (r : ℝ)) := by
      clear hsum_eq; induction r with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, ih]; push_cast
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hnr : ((n : ℝ) + (r : ℝ)) ≠ 0 := by positivity
        have hnr1 : ((n : ℝ) + (r : ℝ) + 1) ≠ 0 := by positivity
        field_simp; ring
    have hpos_nr : 0 ≤ 1 / ((n : ℝ) + (r : ℝ)) := by positivity
    rw [hsum_eq]; refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range r, ‖goodmanSharmaOp (n + j) f - goodmanSharmaOp (n + j + 1) f‖
        ≤ (1 / (n : ℝ) - 1 / ((n : ℝ) + (r : ℝ))) * M := by
          rw [← hsum_le, Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
          have hk_pos : (0 : ℝ) < 1 / (((n + j : ℕ) : ℝ) * (((n + j : ℕ) : ℝ) + 1)) := by
            positivity
          rw [ContinuousMap.norm_le _ (by positivity)]; intro x
          rw [ContinuousMap.sub_apply, Real.norm_eq_abs,
            goodmanSharmaOp_diff_succ (by omega : 1 ≤ n + j) f x, abs_mul, abs_of_pos hk_pos]
          exact mul_le_mul_of_nonneg_left ((abs_le_linftyUnitNorm_of_continuousOn
            (goodmanSharmaOp_inWeightedSobolevW2Zero (n + j + 1) f).2.1 x.2).trans
            (proposition_2_2_g (by omega : 2 ≤ n + j + 1) hf)) hk_pos.le
      _ ≤ (1 / (n : ℝ)) * M := mul_le_mul_of_nonneg_right (by linarith) hM0
  have ht : Tendsto (fun r : ℕ ↦ goodmanSharmaOp (n + r) f) atTop (𝓝 f) := by
    simpa [Nat.add_comm] using (tendsto_add_atTop_iff_nat n).mpr (tendsto_goodmanSharmaOp f)
  exact le_of_tendsto' (tendsto_const_nhds.sub ht).norm htele

/-- **Proposition 2.2 (f)**: $\lim_{n \to \infty} \widetilde{U}_n f = f$ in $C([0, 1])$ for every
$f \in W^2(\varphi)[0, 1]$ (`main.tex` Proposition 2.2). -/
theorem proposition_2_2_f {f : C(unitInterval, ℝ)} (hf : InWeightedSobolevW2 f) :
    Tendsto (fun n ↦ modifiedGoodmanSharmaOp n f) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let M : ℝ := linftyUnitNorm (weightedSecondDeriv f)
  have hM0 : 0 ≤ M := linftyUnitNorm_nonneg _
  refine squeeze_zero_norm' ?_ (by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * M) :
    Tendsto (fun n : ℕ ↦ (2 / (n : ℝ)) * M) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff_norm : ‖modifiedGoodmanSharmaOp n f - goodmanSharmaOp n f‖ ≤ (1 / (n : ℝ)) * M := by
    rw [ContinuousMap.norm_le _ (by positivity)]; intro x
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs,
      modifiedGoodmanSharmaOp_apply_eq_sub n f x,
      show (goodmanSharmaOp n f x - (1 / (n : ℝ)) *
            weightedSecondDeriv (goodmanSharmaOp n f) (x : ℝ)) - goodmanSharmaOp n f x =
          -((1 / (n : ℝ)) * weightedSecondDeriv (goodmanSharmaOp n f) (x : ℝ)) by ring,
      abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
    exact mul_le_mul_of_nonneg_left ((abs_le_linftyUnitNorm_of_continuousOn
      (goodmanSharmaOp_inWeightedSobolevW2Zero n f).2.1 x.2).trans
      (proposition_2_2_g hn hf)) (by positivity)
  have h1 := norm_goodmanSharmaOp_sub_le (by omega : 1 ≤ n) hf
  calc ‖modifiedGoodmanSharmaOp n f - f‖
      ≤ ‖goodmanSharmaOp n f - f‖ + ‖modifiedGoodmanSharmaOp n f - goodmanSharmaOp n f‖ := by
        simpa [sub_add_sub_cancel'] using
          norm_add_le (goodmanSharmaOp n f - f) (modifiedGoodmanSharmaOp n f - goodmanSharmaOp n f)
    _ ≤ (1 / (n : ℝ)) * M + (1 / (n : ℝ)) * M := add_le_add h1 hdiff_norm
    _ = (2 / (n : ℝ)) * M := by ring

end Papers.arxiv_2410_06908

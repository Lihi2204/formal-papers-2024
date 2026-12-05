module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassili N. Kolokoltsov, Egor M. Dranov,
   Denis E. Piskun, "A new approach to the theory of optimal income tax", arXiv:2408.14476 (v1),
   https://arxiv.org/abs/2408.14476. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2408_14476.LogarithmicUtility
public import Papers.arxiv_2408_14476.TwoBracketWelfare

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Compiled-Source Discrepancy Counterexamples (`arXiv:2408.14476v1`)

Compiling Lean 4 counterexamples on genuine probability densities and real numbers for the three
compiled-source discrepancies in `kolvegaarx24.tex`
(`arXiv:2408.14476v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `uniform10Density`, `uniform10Density_nonneg`, `integrableOn_uniform10Density`,
  `integral_uniform10Density_Ioi`, `integrableOn_sq_mul_uniform10Density`,
  `integral_sq_mul_uniform10Density_Ioi`: the `Uniform[0, 10]` skill density `f(n) = 1 / 10` on
  `(0, 10)` and `0` elsewhere, verified as a genuine probability density on `(0, ∞)` with finite
  second moment `E[N^2] = 100 / 3`.
* `twoBracketConvexAlphaLiteral`, `erratum1_convexAlphaLiteral_ne_convexAlpha`,
  `erratum1_expectedTax_convexAlphaLiteral_ne_zero`: counterexample for line 335
  (`\eqref{eqaltwo2}`), where the middle term integrates `f(n)` over `β₁..β₂` instead of `n₁..n₂`.
* `twoBracketConcaveUtilityLiteral`, `erratum2_concaveUtilityLiteral_ne_concaveUtility`,
  `erratum2_concaveUtilityLiteral_eq_half_noTax`: counterexample for line 523, where an extraneous
  factor of `1 / 2` appears in the first integral `0..n₃`.
* `logUtilityLiteral`, `logUtility`, `logEffortMax`,
  `erratum3_logEffortMax_not_isMaxOn_literal`, `erratum3_logEffortMax_isMaxOn_repaired`:
  counterexample for line 592 vs. lines 597–636, showing that `l_max(n)` from line 597 does not
  maximize `ln(c) + A ln(1 - l)` on `[0, 1)` at `(A, α, β, n) = (2, 1, 1, 2)` whereas it does
  maximize `A ln(c) + ln(1 - l)`.
-/

@[expose] public section

namespace Papers.arxiv_2408_14476

open MeasureTheory Set

/-! ### Genuine `Uniform[0, 10]` Skill Probability Density -/

/-- Probability density `f(n) = 1 / 10` on `(0, 10)` and `0` elsewhere for the `Uniform[0, 10]`
skill distribution used in `arXiv:2408.14476v1`. -/
noncomputable def uniform10Density : ℝ → ℝ :=
  Set.indicator (Set.Ioo 0 10) (fun _ ↦ (1 : ℝ) / 10)

theorem uniform10Density_def :
    uniform10Density = Set.indicator (Set.Ioo 0 10) (fun _ ↦ (1 : ℝ) / 10) := rfl

@[simp]
theorem uniform10Density_apply_of_mem {n : ℝ} (hn : n ∈ Set.Ioo (0 : ℝ) 10) :
    uniform10Density n = 1 / 10 :=
  Set.indicator_of_mem hn _

@[simp]
theorem uniform10Density_apply_of_notMem {n : ℝ} (hn : n ∉ Set.Ioo (0 : ℝ) 10) :
    uniform10Density n = 0 :=
  Set.indicator_of_notMem hn _

/-- `uniform10Density` is everywhere nonnegative. -/
theorem uniform10Density_nonneg (n : ℝ) : 0 ≤ uniform10Density n :=
  Set.indicator_nonneg (fun _ _ ↦ by norm_num) n

/-- `uniform10Density` is integrable on `Set.Ioi 0`. -/
theorem integrableOn_uniform10Density : IntegrableOn uniform10Density (Set.Ioi 0) :=
  ((integrable_indicator_iff measurableSet_Ioo).mpr
    (integrableOn_const (hs := measure_Ioo_lt_top.ne))).integrableOn

/-- `uniform10Density` has total probability mass `1` on `Set.Ioi 0`. -/
theorem integral_uniform10Density_Ioi : ∫ n in Set.Ioi 0, uniform10Density n = 1 := by
  rw [uniform10Density_def, setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr Ioo_subset_Ioi_self, setIntegral_const, Real.volume_real_Ioo]
  norm_num

/-- `n ↦ n ^ 2 * uniform10Density n` is integrable on `Set.Ioi 0`. -/
theorem integrableOn_sq_mul_uniform10Density :
    IntegrableOn (fun n ↦ n ^ 2 * uniform10Density n) (Set.Ioi 0) := by
  have hfun : (fun n ↦ n ^ 2 * uniform10Density n) =
      Set.indicator (Set.Ioo 0 10) (fun n ↦ n ^ 2 * ((1 : ℝ) / 10)) := by
    ext n
    by_cases hn : n ∈ Set.Ioo (0 : ℝ) 10 <;> simp [hn]
  rw [hfun]
  refine ((integrable_indicator_iff measurableSet_Ioo).mpr ?_).integrableOn
  exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self

private lemma intervalIntegral_uniform10Density {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hb10 : b ≤ 10) : ∫ n in a..b, uniform10Density n = (b - a) / 10 := by
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
    uniform10Density_def, setIntegral_indicator measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo ha0 hb10), setIntegral_const, Real.volume_real_Ioo,
    max_eq_left (sub_nonneg.mpr hab)]
  ring

private lemma intervalIntegral_sq_mul_uniform10Density {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hb10 : b ≤ 10) :
    ∫ n in a..b, n ^ 2 * uniform10Density n = (b ^ 3 - a ^ 3) / 30 := by
  have h_eq : ∫ n in a..b, n ^ 2 * uniform10Density n =
      ∫ n in a..b, n ^ 2 * ((1 : ℝ) / 10) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun n hn ↦ ?_
    rw [uniform10Density_apply_of_mem ⟨lt_of_le_of_lt ha0 hn.1, lt_of_lt_of_le hn.2 hb10⟩]
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ t ^ 3 * ((1 : ℝ) / 30)) (x ^ 2 * ((1 : ℝ) / 10)) x := fun x _ ↦ by
    convert ((hasDerivAt_pow 3 x).mul_const ((1 : ℝ) / 30)) using 1
    ring
  rw [h_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  ring

/-- Second moment `E[N^2] = 100 / 3` of `uniform10Density` on `Set.Ioi 0`. -/
theorem integral_sq_mul_uniform10Density_Ioi :
    ∫ n in Set.Ioi 0, n ^ 2 * uniform10Density n = 100 / 3 := by
  have hfun : (fun n ↦ n ^ 2 * uniform10Density n) =
      Set.indicator (Set.Ioo 0 10) (fun n ↦ n ^ 2 * ((1 : ℝ) / 10)) := by
    ext n
    by_cases hn : n ∈ Set.Ioo (0 : ℝ) 10 <;> simp [hn]
  rw [hfun, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 10,
      HasDerivAt (fun t : ℝ ↦ t ^ 3 * ((1 : ℝ) / 30)) (x ^ 2 * ((1 : ℝ) / 10)) x := fun x _ ↦ by
    convert ((hasDerivAt_pow 3 x).mul_const ((1 : ℝ) / 30)) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 10)]
  norm_num

/-! ### Erratum 1: Line 335 (`\eqref{eqaltwo2}`), Convex-Tax Budget-Balance Limits -/

/-- Literal balanced-budget subsidy formula printed in `\eqref{eqaltwo2}` (line 335 of
`arXiv:2408.14476v1`) for `β₁ ≥ β₂`, which integrates `f(n)` over `β₁..β₂` instead of
`kinkSkill₁ β₁ y₁..kinkSkill₂ β₂ y₁`. -/
noncomputable def twoBracketConvexAlphaLiteral (f : ℝ → ℝ) (β₁ β₂ y₁ : ℝ) : ℝ :=
  (∫ n in (0 : ℝ)..kinkSkill₁ β₁ y₁, (1 - β₁) * β₁ * n ^ 2 * f n) +
    (1 - β₁) * y₁ * (∫ n in β₁..β₂, f n) +
    ∫ n in Ioi (kinkSkill₂ β₂ y₁), ((1 - β₂) * β₂ * n ^ 2 + (β₂ - β₁) * y₁) * f n

theorem twoBracketConvexAlphaLiteral_def (f : ℝ → ℝ) (β₁ β₂ y₁ : ℝ) :
    twoBracketConvexAlphaLiteral f β₁ β₂ y₁ =
      (∫ n in (0 : ℝ)..kinkSkill₁ β₁ y₁, (1 - β₁) * β₁ * n ^ 2 * f n) +
        (1 - β₁) * y₁ * (∫ n in β₁..β₂, f n) +
        ∫ n in Ioi (kinkSkill₂ β₂ y₁), ((1 - β₂) * β₂ * n ^ 2 + (β₂ - β₁) * y₁) * f n := rfl

/-- On `Uniform[0, 10]` with `(β₁, β₂, y₁) = (0.8, 0.2, 0.2)`, `n₁ = 1 / 2` and `n₂ = 1`, and the
literal formula `\eqref{eqaltwo2}` differs from the true balanced-budget subsidy
`twoBracketConvexAlpha` by `-11 / 2500`. -/
theorem erratum1_convexAlphaLiteral_ne_convexAlpha :
    twoBracketConvexAlphaLiteral uniform10Density (4 / 5) (1 / 5) (1 / 5) -
      twoBracketConvexAlpha uniform10Density (4 / 5) (1 / 5) (1 / 5) = -11 / 2500 ∧
    twoBracketConvexAlphaLiteral uniform10Density (4 / 5) (1 / 5) (1 / 5) ≠
      twoBracketConvexAlpha uniform10Density (4 / 5) (1 / 5) (1 / 5) := by
  have hn1 : kinkSkill₁ (4 / 5) (1 / 5) = 1 / 2 := by
    rw [kinkSkill₁_def, show ((1 : ℝ) / 5) / (4 / 5) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hn2 : kinkSkill₂ (1 / 5) (1 / 5) = 1 := by
    rw [kinkSkill₂_def, div_self (by norm_num), Real.sqrt_one]
  have hint_lit : ∫ n in (4 / 5 : ℝ)..(1 / 5), uniform10Density n = -3 / 50 := by
    rw [intervalIntegral.integral_symm,
      intervalIntegral_uniform10Density (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hint_rep : ∫ n in (1 / 2 : ℝ)..1, uniform10Density n = 1 / 20 := by
    rw [intervalIntegral_uniform10Density (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hdiff : twoBracketConvexAlphaLiteral uniform10Density (4 / 5) (1 / 5) (1 / 5) -
      twoBracketConvexAlpha uniform10Density (4 / 5) (1 / 5) (1 / 5) = -11 / 2500 := by
    rw [twoBracketConvexAlphaLiteral_def, twoBracketConvexAlpha_def, hn1, hn2, hint_lit, hint_rep]
    ring
  exact ⟨hdiff, fun heq ↦ by linarith⟩

/-- Consequently, substituting the literal subsidy from `\eqref{eqaltwo2}` into the convex
two-bracket tax schedule violates budget balance on `Uniform[0, 10]` at `(0.8, 0.2, 0.2)`. -/
theorem erratum1_expectedTax_convexAlphaLiteral_ne_zero :
    expectedTax uniform10Density
      (twoBracketTax (twoBracketConvexAlphaLiteral uniform10Density (4 / 5) (1 / 5) (1 / 5))
        (4 / 5) (1 / 5) (1 / 5))
      (twoBracketEffort (4 / 5) (1 / 5) (1 / 5)) ≠ 0 := by
  rw [ne_eq, expectedTax_twoBracket_convex_eq_zero_iff
    (fun n _ ↦ uniform10Density_nonneg n) integrableOn_uniform10Density
    integral_uniform10Density_Ioi integrableOn_sq_mul_uniform10Density
    (by norm_num) (by norm_num) (by norm_num)]
  exact erratum1_convexAlphaLiteral_ne_convexAlpha.2

/-! ### Erratum 2: Line 523, Extraneous Factor `1 / 2` in Concave Expected Utility -/

/-- Literal reduced expected utility formula printed on line 523 of `arXiv:2408.14476v1` for
`β₁ ≤ β₂`, which includes an extraneous factor of `1 / 2` in the first integral `0..n₃`. -/
noncomputable def twoBracketConcaveUtilityLiteral (f : ℝ → ℝ) (β₁ β₂ y₁ : ℝ) : ℝ :=
  (∫ n in (0 : ℝ)..kinkSkill₃ β₁ β₂ y₁, (1 / 2) * (β₁ - β₁ ^ 2 / 2) * n ^ 2 * f n) +
    ∫ n in Ioi (kinkSkill₃ β₁ β₂ y₁), (β₂ - β₂ ^ 2 / 2) * n ^ 2 * f n

theorem twoBracketConcaveUtilityLiteral_def (f : ℝ → ℝ) (β₁ β₂ y₁ : ℝ) :
    twoBracketConcaveUtilityLiteral f β₁ β₂ y₁ =
      (∫ n in (0 : ℝ)..kinkSkill₃ β₁ β₂ y₁, (1 / 2) * (β₁ - β₁ ^ 2 / 2) * n ^ 2 * f n) +
        ∫ n in Ioi (kinkSkill₃ β₁ β₂ y₁), (β₂ - β₂ ^ 2 / 2) * n ^ 2 * f n := rfl

/-- On `Uniform[0, 10]` at the no-tax point `(β₁, β₂, y₁) = (1, 1, 1)` (where `n₃ = 1`), the
literal formula on line 523 evaluates to `1999 / 120`, whereas `twoBracketConcaveUtility` (and
`expectedUtility` under no tax) equals `(1 / 2) E[N^2] = 50 / 3`. -/
theorem erratum2_concaveUtilityLiteral_ne_concaveUtility :
    twoBracketConcaveUtilityLiteral uniform10Density 1 1 1 = 1999 / 120 ∧
    twoBracketConcaveUtility uniform10Density 1 1 1 = 50 / 3 ∧
    expectedUtility uniform10Density (twoBracketTax 0 1 1 1) (twoBracketEffort 1 1 1) = 50 / 3 ∧
    twoBracketConcaveUtilityLiteral uniform10Density 1 1 1 ≠
      twoBracketConcaveUtility uniform10Density 1 1 1 := by
  have hn3 : kinkSkill₃ 1 1 1 = 1 := by
    rw [kinkSkill₃_def, show (2 * (1 : ℝ)) / (1 + 1) = 1 by norm_num, Real.sqrt_one]
  have hint_lo : ∫ n in (0 : ℝ)..1, n ^ 2 * uniform10Density n = 1 / 30 := by
    rw [intervalIntegral_sq_mul_uniform10Density (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hint_hi : ∫ n in Ioi (1 : ℝ), n ^ 2 * uniform10Density n = 333 / 10 := by
    have hsplit : ∫ n in Ioi (0 : ℝ), n ^ 2 * uniform10Density n =
        (∫ n in (0 : ℝ)..1, n ^ 2 * uniform10Density n) +
          ∫ n in Ioi (1 : ℝ), n ^ 2 * uniform10Density n :=
      (intervalIntegral.integral_interval_add_Ioi integrableOn_sq_mul_uniform10Density
        (integrableOn_sq_mul_uniform10Density.mono_set (Ioi_subset_Ioi (by norm_num)))).symm
    linarith [integral_sq_mul_uniform10Density_Ioi]
  have hlit : twoBracketConcaveUtilityLiteral uniform10Density 1 1 1 = 1999 / 120 := by
    rw [twoBracketConcaveUtilityLiteral_def, hn3]
    have h1 : (∫ n in (0 : ℝ)..1,
        (1 / 2 : ℝ) * (1 - 1 ^ 2 / 2) * n ^ 2 * uniform10Density n) =
        (1 / 4 : ℝ) * ∫ n in (0 : ℝ)..1, n ^ 2 * uniform10Density n := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun n _ ↦ by ring
    have h2 : (∫ n in Ioi (1 : ℝ), (1 - 1 ^ 2 / 2 : ℝ) * n ^ 2 * uniform10Density n) =
        (1 / 2 : ℝ) * ∫ n in Ioi (1 : ℝ), n ^ 2 * uniform10Density n := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun n _ ↦ by ring
    rw [h1, h2, hint_lo, hint_hi]
    norm_num
  have hrep : twoBracketConcaveUtility uniform10Density 1 1 1 = 50 / 3 := by
    rw [twoBracketConcaveUtility_def, hn3]
    have h1 : (∫ n in (0 : ℝ)..1, (1 - 1 ^ 2 / 2 : ℝ) * n ^ 2 * uniform10Density n) =
        (1 / 2 : ℝ) * ∫ n in (0 : ℝ)..1, n ^ 2 * uniform10Density n := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun n _ ↦ by ring
    have h2 : (∫ n in Ioi (1 : ℝ), (1 - 1 ^ 2 / 2 : ℝ) * n ^ 2 * uniform10Density n) =
        (1 / 2 : ℝ) * ∫ n in Ioi (1 : ℝ), n ^ 2 * uniform10Density n := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun n _ ↦ by ring
    rw [h1, h2, hint_lo, hint_hi]
    norm_num
  have htax0 :
      expectedTax uniform10Density (twoBracketTax 0 1 1 1) (twoBracketEffort 1 1 1) = 0 := by
    rw [expectedTax_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun n _ ↦ ?_
    rw [twoBracketTax_eq_linearTax, linearTax_def]
    ring
  have heu : expectedUtility uniform10Density (twoBracketTax 0 1 1 1)
      (twoBracketEffort 1 1 1) = 50 / 3 := by
    rw [twoBracket_expectedUtility_concave (fun n _ ↦ uniform10Density_nonneg n)
      integrableOn_uniform10Density integrableOn_sq_mul_uniform10Density
      (by norm_num) (by norm_num) (by norm_num) htax0, ← twoBracketConcaveUtility_def, hrep]
  exact ⟨hlit, hrep, heu, fun heq ↦ by linarith⟩

/-- When `y₁ = 100` (so `n₃ = 10` covers the full `[0, 10]` support), the literal formula on
line 523 drops an entire factor of `1 / 2`, yielding `25 / 3` instead of `50 / 3`. -/
theorem erratum2_concaveUtilityLiteral_eq_half_noTax :
    twoBracketConcaveUtilityLiteral uniform10Density 1 1 100 = 25 / 3 ∧
    twoBracketConcaveUtility uniform10Density 1 1 100 = 50 / 3 := by
  have hn3 : kinkSkill₃ 1 1 100 = 10 := by
    rw [kinkSkill₃_def, show (2 * (100 : ℝ)) / (1 + 1) = 10 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hint_lo : ∫ n in (0 : ℝ)..10, n ^ 2 * uniform10Density n = 100 / 3 := by
    rw [intervalIntegral_sq_mul_uniform10Density (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hint_hi : ∫ n in Ioi (10 : ℝ), n ^ 2 * uniform10Density n = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun n (hn : 10 < n) ↦ ?_
    rw [uniform10Density_apply_of_notMem (fun hmem ↦ by linarith [hmem.2]), mul_zero]
  constructor
  · rw [twoBracketConcaveUtilityLiteral_def, hn3]
    have h1 : (∫ n in (0 : ℝ)..10,
        (1 / 2 : ℝ) * (1 - 1 ^ 2 / 2) * n ^ 2 * uniform10Density n) =
        (1 / 4 : ℝ) * ∫ n in (0 : ℝ)..10, n ^ 2 * uniform10Density n := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun n _ ↦ by ring
    have h2 : (∫ n in Ioi (10 : ℝ), (1 - 1 ^ 2 / 2 : ℝ) * n ^ 2 * uniform10Density n) =
        (1 / 2 : ℝ) * ∫ n in Ioi (10 : ℝ), n ^ 2 * uniform10Density n := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun n _ ↦ by ring
    rw [h1, h2, hint_lo, hint_hi]
    norm_num
  · rw [twoBracketConcaveUtility_def, hn3]
    have h1 : (∫ n in (0 : ℝ)..10, (1 - 1 ^ 2 / 2 : ℝ) * n ^ 2 * uniform10Density n) =
        (1 / 2 : ℝ) * ∫ n in (0 : ℝ)..10, n ^ 2 * uniform10Density n := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun n _ ↦ by ring
    have h2 : (∫ n in Ioi (10 : ℝ), (1 - 1 ^ 2 / 2 : ℝ) * n ^ 2 * uniform10Density n) =
        (1 / 2 : ℝ) * ∫ n in Ioi (10 : ℝ), n ^ 2 * uniform10Density n := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun n _ ↦ by ring
    rw [h1, h2, hint_lo, hint_hi]
    norm_num

/-! ### Erratum 3: Line 592 vs. Lines 597–636, Logarithmic Utility Coefficient `A` -/

/-- Literal logarithmic utility `ln(c) + A ln(1 - l)` printed on line 592 of
`arXiv:2408.14476v1`. -/
noncomputable def logUtilityLiteral (A c l : ℝ) : ℝ :=
  Real.log c + A * Real.log (1 - l)

@[simp, grind =]
theorem logUtilityLiteral_apply (A c l : ℝ) :
    logUtilityLiteral A c l = Real.log c + A * Real.log (1 - l) := rfl

/-- At `(A, α, β, n) = (2, 1, 1, 2)`, `logEffortMax 2 1 1 2 = 1 / 2`, which does NOT maximize the
literal utility `l ↦ ln(1 + 2 l) + 2 ln(1 - l)` on `[0, 1)` (it is strictly dominated by `l = 1 / 4`
and `l = 0`). -/
theorem erratum3_logEffortMax_not_isMaxOn_literal :
    logEffortMax 2 1 1 2 = 1 / 2 ∧
    logUtilityLiteral 2 (afterTaxIncome (linearTax 1 1) (2 * logEffortMax 2 1 1 2))
        (logEffortMax 2 1 1 2) <
      logUtilityLiteral 2 (afterTaxIncome (linearTax 1 1) (2 * (1 / 4))) (1 / 4) ∧
    ¬ IsMaxOn (fun l ↦ logUtilityLiteral 2 (afterTaxIncome (linearTax 1 1) (2 * l)) l)
        (Set.Ico 0 1) (logEffortMax 2 1 1 2) := by
  have hl : logEffortMax 2 1 1 2 = 1 / 2 := by
    rw [logEffortMax_def]
    norm_num
  have hval_half :
      logUtilityLiteral 2 (afterTaxIncome (linearTax 1 1) (2 * (1 / 2))) (1 / 2) =
        Real.log (1 / 2) := by
    simp only [logUtilityLiteral_apply, afterTaxIncome_apply, linearTax_def]
    norm_num
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  have hval_quarter :
      logUtilityLiteral 2 (afterTaxIncome (linearTax 1 1) (2 * (1 / 4))) (1 / 4) =
        Real.log (27 / 32) := by
    simp only [logUtilityLiteral_apply, afterTaxIncome_apply, linearTax_def]
    norm_num
    rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 3 / 4),
      ← Real.log_mul (by norm_num) (by positivity)]
    norm_num
  have hlt : logUtilityLiteral 2 (afterTaxIncome (linearTax 1 1) (2 * logEffortMax 2 1 1 2))
      (logEffortMax 2 1 1 2) <
      logUtilityLiteral 2 (afterTaxIncome (linearTax 1 1) (2 * (1 / 4))) (1 / 4) := by
    rw [hl, hval_half, hval_quarter]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨hl, hlt, fun hmax ↦ ?_⟩
  rw [isMaxOn_iff] at hmax
  have hle := hmax (1 / 4) (by norm_num)
  linarith

/-- By contrast, at `(A, α, β, n) = (2, 1, 1, 2)`, `logEffortMax 2 1 1 2 = 1 / 2` DOES maximize the
repaired utility `l ↦ 2 ln(1 + 2 l) + ln(1 - l)` on `[0, 1)`. -/
theorem erratum3_logEffortMax_isMaxOn_repaired :
    IsMaxOn (fun l ↦ logUtility 2 (afterTaxIncome (linearTax 1 1) (2 * l)) l)
      (Set.Ico 0 1) (logEffortMax 2 1 1 2) := by
  have hl : logEffortMax 2 1 1 2 = 1 / 2 := by
    rw [logEffortMax_def]
    norm_num
  rw [hl, isMaxOn_iff]
  intro l hl_mem
  simp only [logUtility_def, afterTaxIncome_apply, linearTax_def]
  have h1l_pos : 0 < 1 - l := by linarith [hl_mem.2]
  have hc_eq : 2 * l - (-1 + (1 - 1) * (2 * l)) = 1 + 2 * l := by ring
  have hc_rhs : 2 * (1 / 2 : ℝ) - (-1 + (1 - 1) * (2 * (1 / 2))) = 1 + 2 * (1 / 2) := by ring
  rw [hc_eq, hc_rhs]
  have hprod_le : (1 + 2 * l) ^ 2 * (1 - l) ≤ 2 := by
    have hid : (1 + 2 * l) ^ 2 * (1 - l) + (2 * l - 1) ^ 2 * (l + 1) = 2 := by ring
    have hnonneg : 0 ≤ (2 * l - 1) ^ 2 * (l + 1) :=
      mul_nonneg (sq_nonneg _) (by linarith [hl_mem.1])
    linarith
  have hlog_lhs : (2 : ℝ) * Real.log (1 + 2 * l) + Real.log (1 - l) =
      Real.log ((1 + 2 * l) ^ 2 * (1 - l)) := by
    rw [show (2 : ℝ) * Real.log (1 + 2 * l) = ((2 : ℕ) : ℝ) * Real.log (1 + 2 * l) by norm_num,
      ← Real.log_pow]
    exact (Real.log_mul (pow_ne_zero 2 (by linarith [hl_mem.1] : 1 + 2 * l ≠ 0))
      h1l_pos.ne').symm
  have hlog_rhs : (2 : ℝ) * Real.log (1 + 2 * (1 / 2 : ℝ)) + Real.log (1 - 1 / 2) =
      Real.log 2 := by
    norm_num
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  rw [hlog_lhs, hlog_rhs]
  exact Real.log_le_log (mul_pos (sq_pos_of_pos (by linarith [hl_mem.1])) h1l_pos) hprod_le

end Papers.arxiv_2408_14476

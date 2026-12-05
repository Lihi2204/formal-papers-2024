module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Dickens, Eric Bax, Alexander
   Saydakov, "Key Compression Limits for $k$-Minimum Value Sketches", arXiv:2409.02852 (v1),
   https://arxiv.org/abs/2409.02852. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.OrderStatistic.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Cdf

/-!
# Discretized Beta(1, n) Entropy and Approximation Error

Formalizes the uniform order-statistic expectation from Section 2, the uniform warm-up entropy
`H_U`, the discretized `Beta(1, n)` entropy bounds (`H_{B|S}`), and the approximation error
analysis (`O(n ln n / s)`) from Section 4 and Appendix A.1 of Dickens, Bax, and Saydakov
(arXiv:2409.02852v1), using standard Lean axioms.

## Main declarations

- `uniformEntropy_eq_log`, `uniformEntropyBits_eq_log_div_log_two`: entropy of the uniform
  distribution on `Fin s`.
- `integral_orderStatistic_pi_uniformMeasure`, `integral_id_betaMeasure_one`: expected value
  `(j + 1) / (n + 1)` of the `j`-th uniform order statistic and `1 / (n + 1)` for `Beta(1, n)`.
- `betaOneEntropy`, `betaOneEntropy_eq`: differential entropy `-Real.log n + (n - 1) / n` of
  `Beta(1, n)`.
- `discretizeUnit`, `betaDiscretizedPMF`, `map_discretizeUnit_betaMeasure`,
  `entropyBetaDiscretized`: discretization of `Beta(1, n)` onto `Fin s`.
- `entropyBetaDiscretized_one`, `log_sub_betaOneEntropy_le_entropyBetaDiscretized`: exact value at
  `n = 1` and concavity lower bound for `H_{B|S}`.
- `entropyBetaDiscretized_sub_approx_le_exp`, `entropyBetaDiscretized_sub_approx_le`,
  `entropyBetaDiscretized_error_isBigO_atTop`: explicit `(n * Real.log n + 2 * exp (-1)) / s`
  and `2 * (n * Real.log n / s)` upper bounds and `IsBigO` statement.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_02852

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

/-! ## Section 1: Uniform Warm-up Entropy -/

/-- The natural-logarithm Shannon entropy of the uniform distribution on `Fin s` equals
`Real.log s`. -/
theorem uniformEntropy_eq_log (s : ℕ) [NeZero s] :
    InformationTheory.pmfShannonEntropyReal (PMF.uniformFintype (Fin s)) = Real.log s := by
  have h := (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff
    (PMF.uniformFintype (Fin s))).2 rfl
  simpa using h

/-- The base-`D` Shannon entropy of the uniform distribution on `Fin s` equals
`Real.log s / Real.log D`. -/
theorem uniformEntropyBase_eq_log_div (s : ℕ) [NeZero s] (D : ℕ) :
    InformationTheory.pmfEntropyBase D (PMF.uniformFintype (Fin s)) =
      Real.log s / Real.log D := by
  rw [InformationTheory.pmfEntropyBase_def, ← InformationTheory.pmfShannonEntropyReal_def,
    uniformEntropy_eq_log]

/-- The binary Shannon entropy (in bits) of the uniform distribution on `Fin s` equals
`Real.log s / Real.log 2`. -/
theorem uniformEntropyBits_eq_log_div_log_two (s : ℕ) [NeZero s] :
    InformationTheory.pmfEntropyBase 2 (PMF.uniformFintype (Fin s)) = Real.log s / Real.log 2 :=
  uniformEntropyBase_eq_log_div s 2

/-! ## Section 2: Uniform Order-Statistic Expectation -/

/-- The expected value of the `j`-th order statistic (0-indexed) of `n` independent
`Uniform(0, 1)` samples is `(j + 1) / (n + 1)`. -/
theorem integral_orderStatistic_pi_uniformMeasure {n : ℕ} (j : Fin n) :
    ∫ x, TauCeti.orderStatistic j x
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) =
      ((j : ℝ) + 1) / ((n : ℝ) + 1) := by
  have hmap := MeasureTheory.integral_map (μ := Measure.pi fun _ : Fin n ↦
    TauCeti.Probability.uniformMeasure 0 1) (φ := TauCeti.orderStatistic j)
    (TauCeti.measurable_orderStatistic j).aemeasurable
    (f := id) measurable_id.aestronglyMeasurable
  have ha : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (n : ℝ) - j := by
    rw [sub_pos]
    exact_mod_cast j.isLt
  calc
    ∫ x, TauCeti.orderStatistic j x
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)
      = ∫ y, y ∂((Measure.pi fun _ : Fin n ↦
          TauCeti.Probability.uniformMeasure 0 1).map (TauCeti.orderStatistic j)) := hmap.symm
    _ = ∫ y, y ∂ProbabilityTheory.betaMeasure ((j : ℝ) + 1) ((n : ℝ) - j) := by
      rw [TauCeti.Probability.map_orderStatistic_pi_uniformMeasure j]
    _ = ((j : ℝ) + 1) / (((j : ℝ) + 1) + ((n : ℝ) - j)) :=
      TauCeti.Probability.integral_id_betaMeasure ha hb
    _ = ((j : ℝ) + 1) / ((n : ℝ) + 1) := by congr 1; ring

/-- The expected value of the `Beta(1, n)` distribution for `0 < n` is `1 / (n + 1)`. -/
theorem integral_id_betaMeasure_one {n : ℕ} (hn : 0 < n) :
    ∫ x, x ∂ProbabilityTheory.betaMeasure 1 (n : ℝ) = 1 / ((n : ℝ) + 1) := by
  rw [TauCeti.Probability.integral_id_betaMeasure one_pos (Nat.cast_pos.mpr hn), add_comm]

/-- The expected value of the minimum order statistic (`j = 0`) of `n` independent
`Uniform(0, 1)` samples is `1 / (n + 1)`. -/
theorem integral_orderStatistic_zero_pi_uniformMeasure (n : ℕ) [NeZero n] :
    ∫ x, TauCeti.orderStatistic (0 : Fin n) x
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) =
      1 / ((n : ℝ) + 1) := by
  simpa using integral_orderStatistic_pi_uniformMeasure (0 : Fin n)

/-! ## Section 3: Differential Entropy of `Beta(1, n)` -/

/-- The differential entropy of `Beta(1, n)` over `(0, 1)`. -/
def betaOneEntropy (n : ℕ) : ℝ :=
  - ∫ x in Set.Ioo (0 : ℝ) 1,
    ProbabilityTheory.betaPDFReal 1 n x * Real.log (ProbabilityTheory.betaPDFReal 1 n x)

/-- Definitional unfolding of `betaOneEntropy`. -/
lemma betaOneEntropy_def (n : ℕ) :
    betaOneEntropy n = - ∫ x in Set.Ioo (0 : ℝ) 1,
      ProbabilityTheory.betaPDFReal 1 n x * Real.log (ProbabilityTheory.betaPDFReal 1 n x) := by
  rfl

private lemma betaPDFReal_one_nat_eq {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.betaPDFReal 1 (n : ℝ) x = (n : ℝ) * (1 - x) ^ (n - 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [ProbabilityTheory.betaPDFReal]
  split_ifs with hx'
  · rw [ProbabilityTheory.beta_one_left hn_pos, one_div_one_div, sub_self, Real.rpow_zero,
      mul_one, ← Nat.cast_one, ← Nat.cast_sub hn, Real.rpow_natCast]
  · exact absurd hx hx'

private lemma integral_pow_mul_log_unit {n : ℕ} (hn : 2 ≤ n) :
    ∫ u in (0 : ℝ)..1, u ^ (n - 1) * Real.log u = -1 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set F : ℝ → ℝ := fun u ↦ u ^ n * Real.log u / n - u ^ n / (n : ℝ) ^ 2
  have hmul_eq : ∀ u : ℝ, u ^ n * Real.log u = u ^ (n - 1) * (u * Real.log u) := fun u ↦ by
    have hsucc : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hsucc, pow_succ]
    ring
  have hcontF : ContinuousOn F (Set.Icc 0 1) := by
    have hcont : Continuous F := by
      have h1 : Continuous fun u : ℝ ↦ u ^ n * Real.log u := by
        simp_rw [hmul_eq]
        exact (continuous_pow (n - 1)).mul Real.continuous_mul_log
      exact (h1.div_const (n : ℝ)).sub ((continuous_pow n).div_const ((n : ℝ) ^ 2))
    exact hcont.continuousOn
  have hintegrand_cont : Continuous fun u : ℝ ↦ u ^ (n - 1) * Real.log u := by
    have hsucc : n - 1 = (n - 2) + 1 := by omega
    have heq : (fun u : ℝ ↦ u ^ (n - 1) * Real.log u) =
        fun u ↦ u ^ (n - 2) * (u * Real.log u) := by
      ext u
      rw [hsucc, pow_succ]
      ring
    rw [heq]
    exact (continuous_pow (n - 2)).mul Real.continuous_mul_log
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt F (u ^ (n - 1) * Real.log u) (Set.Ioi u) u := by
    intro u hu
    have hu_ne : u ≠ 0 := hu.1.ne'
    have h1 := ((hasDerivAt_pow n u).mul (Real.hasDerivAt_log hu_ne)).div_const (n : ℝ)
    have h2 := (hasDerivAt_pow n u).div_const ((n : ℝ) ^ 2)
    have hd := h1.sub h2
    have hpow : u ^ n = u ^ (n - 1) * u := by
      rw [← pow_succ, show n - 1 + 1 = n by omega]
    have hval : (((n : ℝ) * u ^ (n - 1) * Real.log u + u ^ n * u⁻¹) / n -
        (n : ℝ) * u ^ (n - 1) / (n : ℝ) ^ 2) = u ^ (n - 1) * Real.log u := by
      rw [hpow]
      field_simp [hn_ne, hu_ne]
      ring
    rw [hval] at hd
    exact hd.hasDerivWithinAt
  have hsub := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one
    hcontF hderiv (hintegrand_cont.intervalIntegrable 0 1)
  rw [hsub]
  have hn_ne0 : n ≠ 0 := by omega
  simp [F, zero_pow hn_ne0]
  ring

private lemma betaOneEntropy_eq_integral_negMulLog {n : ℕ} (hn : 1 ≤ n) :
    betaOneEntropy n = ∫ x in (0 : ℝ)..1, Real.negMulLog ((n : ℝ) * (1 - x) ^ (n - 1)) := by
  rw [betaOneEntropy_def, ← integral_neg]
  have hcongr : Set.EqOn
      (fun x ↦ -(ProbabilityTheory.betaPDFReal 1 (n : ℝ) x *
        Real.log (ProbabilityTheory.betaPDFReal 1 (n : ℝ) x)))
      (fun x ↦ Real.negMulLog ((n : ℝ) * (1 - x) ^ (n - 1))) (Set.Ioo (0 : ℝ) 1) := by
    intro x hx
    dsimp only
    rw [betaPDFReal_one_nat_eq hn hx, Real.negMulLog]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]

/-- Exact differential entropy of `Beta(1, n)` for `1 ≤ n`:
`betaOneEntropy n = -Real.log n + (n - 1) / n`. -/
theorem betaOneEntropy_eq {n : ℕ} (hn : 1 ≤ n) :
    betaOneEntropy n = -Real.log n + ((n : ℝ) - 1) / n := by
  rw [betaOneEntropy_eq_integral_negMulLog hn]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [Real.negMulLog]
  have hcomp : ∫ x in (0 : ℝ)..1, Real.negMulLog ((n : ℝ) * (1 - x) ^ (n - 1)) =
      ∫ u in (0 : ℝ)..1, Real.negMulLog ((n : ℝ) * u ^ (n - 1)) := by
    rw [intervalIntegral.integral_comp_sub_left
      (fun u ↦ Real.negMulLog ((n : ℝ) * u ^ (n - 1))) (1 : ℝ)]
    norm_num
  rw [hcomp]
  have hsplit : ∀ u : ℝ, 0 ≤ u →
      Real.negMulLog ((n : ℝ) * u ^ (n - 1)) =
        -(Real.log n) * ((n : ℝ) * u ^ (n - 1)) -
          (n : ℝ) * ((n : ℝ) - 1) * (u ^ (n - 1) * Real.log u) := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · have hnm1 : n - 1 ≠ 0 := by omega
      simp [Real.negMulLog, zero_pow hnm1]
    · have hpow_pos : 0 < u ^ (n - 1) := pow_pos hu_pos (n - 1)
      have hn_pos : (0 : ℝ) < n := by positivity
      rw [Real.negMulLog, Real.log_mul hn_pos.ne' hpow_pos.ne', Real.log_pow]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn]
      rw [hcast]
      ring
  have hcongr : Set.EqOn (fun u ↦ Real.negMulLog ((n : ℝ) * u ^ (n - 1)))
      (fun u ↦ -(Real.log n) * ((n : ℝ) * u ^ (n - 1)) -
        (n : ℝ) * ((n : ℝ) - 1) * (u ^ (n - 1) * Real.log u)) (Set.uIcc 0 1) := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact hsplit u hu.1
  rw [intervalIntegral.integral_congr hcongr]
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ -(Real.log n) * ((n : ℝ) * u ^ (n - 1)))
      volume 0 1 :=
    (continuous_const.mul (continuous_const.mul (continuous_pow (n - 1)))).intervalIntegrable
      0 1
  have hint2 : IntervalIntegrable
      (fun u : ℝ ↦ (n : ℝ) * ((n : ℝ) - 1) * (u ^ (n - 1) * Real.log u)) volume 0 1 := by
    have hsucc : n - 1 = (n - 2) + 1 := by omega
    have hcont : Continuous fun u : ℝ ↦ u ^ (n - 1) * Real.log u := by
      have heq : (fun u : ℝ ↦ u ^ (n - 1) * Real.log u) =
          fun u ↦ u ^ (n - 2) * (u * Real.log u) := by
        ext u
        rw [hsucc, pow_succ]
        ring
      rw [heq]
      exact (continuous_pow (n - 2)).mul Real.continuous_mul_log
    exact (continuous_const.mul hcont).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub hint1 hint2]
  have hpow_int : ∫ u in (0 : ℝ)..1, -(Real.log n) * ((n : ℝ) * u ^ (n - 1)) = -Real.log n := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hpow1 : (n : ℝ) * ∫ u in (0 : ℝ)..1, u ^ (n - 1) = 1 := by
      rw [← intervalIntegral.integral_const_mul]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ ↦ u ^ n) (f' := fun u : ℝ ↦ (n : ℝ) * u ^ (n - 1))
        (fun u _ ↦ hasDerivAt_pow n u)
        ((continuous_const.mul (continuous_pow (n - 1))).intervalIntegrable 0 1)
      have hn0 : n ≠ 0 := by omega
      simpa [zero_pow hn0] using hftc
    rw [hpow1, mul_one]
  rw [hpow_int, intervalIntegral.integral_const_mul, integral_pow_mul_log_unit hn2]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn_ne]
  ring

/-! ## Section 4: Discretization of `Beta(1, n)` onto `Fin s` -/

/-- Map `x : ℝ` to the largest bin index `i : Fin s` with `(i : ℝ) / s ≤ x` (clamped to `0`
below `0` and to `s - 1` at and above `1`). -/
def discretizeUnit (s : ℕ) [NeZero s] (x : ℝ) : Fin s :=
  ⟨min ⌊(s : ℝ) * x⌋₊ (s - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos s) zero_lt_one)⟩

/-- Definitional unfolding of `discretizeUnit`. -/
lemma discretizeUnit_def (s : ℕ) [NeZero s] :
    discretizeUnit s = fun x ↦
      ⟨min ⌊(s : ℝ) * x⌋₊ (s - 1),
        Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos s) zero_lt_one)⟩ := by
  rfl

/-- Coordinate value of `discretizeUnit s x`. -/
lemma discretizeUnit_apply (s : ℕ) [NeZero s] (x : ℝ) :
    (discretizeUnit s x : ℕ) = min ⌊(s : ℝ) * x⌋₊ (s - 1) := by
  rfl

/-- Below and at `0`, `discretizeUnit s x` equals `0`. -/
theorem discretizeUnit_of_nonpos {s : ℕ} [NeZero s] {x : ℝ} (hx : x ≤ 0) :
    discretizeUnit s x = 0 := by
  ext
  have hmul : (s : ℝ) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg s) hx
  rw [discretizeUnit_apply, Nat.floor_of_nonpos hmul, Nat.zero_min, Fin.val_zero]

/-- At and above `1`, `discretizeUnit s x` equals `⟨s - 1, _⟩`. -/
theorem discretizeUnit_of_one_le {s : ℕ} [NeZero s] {x : ℝ} (hx : 1 ≤ x) :
    discretizeUnit s x = ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ := by
  ext
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hmul : (s : ℝ) ≤ (s : ℝ) * x := le_mul_of_one_le_right hs_pos.le hx
  have hle : s - 1 ≤ ⌊(s : ℝ) * x⌋₊ := by
    exact Nat.le_trans (Nat.sub_le s 1) ((Nat.le_floor_iff (by positivity)).2 hmul)
  rw [discretizeUnit_apply, min_eq_right hle]

/-- At `x = 1`, `discretizeUnit s 1` equals `⟨s - 1, _⟩`. -/
@[simp]
theorem discretizeUnit_one (s : ℕ) [NeZero s] :
    discretizeUnit s 1 = ⟨s - 1, Nat.sub_lt (NeZero.pos s) zero_lt_one⟩ :=
  discretizeUnit_of_one_le le_rfl

/-- Characterization of `discretizeUnit s x` on `[0, 1)` in terms of the half-open intervals
`[i / s, (i + 1) / s)`. -/
theorem val_discretizeUnit_eq_iff_of_mem_Ico {s : ℕ} [NeZero s] {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (i : ℕ) :
    (discretizeUnit s x : ℕ) = i ↔ (i : ℝ) / s ≤ x ∧ x < ((i : ℝ) + 1) / s := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hmul_nn : 0 ≤ (s : ℝ) * x := mul_nonneg hs_pos.le hx.1
  have hmul_lt : (s : ℝ) * x < s := (mul_lt_iff_lt_one_right hs_pos).2 hx.2
  have hfloor_lt : ⌊(s : ℝ) * x⌋₊ < s := (Nat.floor_lt hmul_nn).2 hmul_lt
  have hmin : min ⌊(s : ℝ) * x⌋₊ (s - 1) = ⌊(s : ℝ) * x⌋₊ :=
    min_eq_left (Nat.le_pred_of_lt hfloor_lt)
  rw [discretizeUnit_apply, hmin, Nat.floor_eq_iff hmul_nn, div_le_iff₀' hs_pos,
    lt_div_iff₀' hs_pos]

/-- `Fin s`-valued characterization of `discretizeUnit s x` on `[0, 1)`. -/
theorem discretizeUnit_eq_iff_of_mem_Ico {s : ℕ} [NeZero s] {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (i : Fin s) :
    discretizeUnit s x = i ↔ (i : ℝ) / s ≤ x ∧ x < ((i : ℝ) + 1) / s := by
  rw [Fin.ext_iff, val_discretizeUnit_eq_iff_of_mem_Ico hx i.val]

/-- `discretizeUnit s` is monotone on `ℝ`. -/
theorem monotone_discretizeUnit (s : ℕ) [NeZero s] : Monotone (discretizeUnit s) := by
  intro x y hxy
  change (discretizeUnit s x : ℕ) ≤ (discretizeUnit s y : ℕ)
  simp only [discretizeUnit_apply]
  exact min_le_min_right _ (Nat.floor_mono (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg s)))

/-- `discretizeUnit s` is measurable as a function `ℝ → Fin s`. -/
@[fun_prop]
theorem measurable_discretizeUnit (s : ℕ) [NeZero s] : Measurable (discretizeUnit s) := by
  have hfloor : Measurable (fun x : ℝ ↦ ⌊(s : ℝ) * x⌋₊) := by
    have hmono : Monotone (fun x : ℝ ↦ ⌊(s : ℝ) * x⌋₊) := fun x y hxy ↦
      Nat.floor_mono (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg s))
    exact hmono.measurable
  have hmap : Measurable (fun k : ℕ ↦ (⟨min k (s - 1),
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (NeZero.pos s) zero_lt_one)⟩ :
      Fin s)) :=
    measurable_of_countable _
  exact hmap.comp hfloor

private lemma beta_bin_prob_nonneg (n s : ℕ) [NeZero s] (i : Fin s) :
    0 ≤ (1 - (i : ℝ) / s) ^ n - (1 - ((i : ℝ) + 1) / s) ^ n := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hi_le : (i : ℝ) + 1 ≤ s := by exact_mod_cast i.isLt
  have h0 : 0 ≤ 1 - ((i : ℝ) + 1) / s := sub_nonneg.mpr ((div_le_one hs_pos).2 hi_le)
  have hle : 1 - ((i : ℝ) + 1) / s ≤ 1 - (i : ℝ) / s := by
    gcongr
    linarith
  exact sub_nonneg.mpr (pow_le_pow_left₀ h0 hle n)

private lemma beta_bin_prob_sum_eq_one (n s : ℕ) [NeZero n] [NeZero s] :
    ∑ i : Fin s, ((1 - (i : ℝ) / s) ^ n - (1 - ((i : ℝ) + 1) / s) ^ n) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (1 - (k : ℝ) / s) ^ n - (1 - ((k : ℝ) + 1) / s) ^ n)]
  have heq : ∀ k ∈ Finset.range s,
      (1 - (k : ℝ) / s) ^ n - (1 - ((k : ℝ) + 1) / s) ^ n =
        (1 - (k : ℝ) / s) ^ n - (1 - ((k + 1 : ℕ) : ℝ) / s) ^ n := by
    intro k _
    push_cast
    rfl
  rw [Finset.sum_congr rfl heq, Finset.sum_range_sub' (fun k : ℕ ↦ (1 - (k : ℝ) / s) ^ n) s]
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have hn_ne : n ≠ 0 := NeZero.ne n
  simp [hs_ne, zero_pow hn_ne]

/-- The discrete probability mass function on `Fin s` obtained by discretizing `Beta(1, n)`. -/
def betaDiscretizedPMF (n s : ℕ) [NeZero n] [NeZero s] : PMF (Fin s) :=
  PMF.ofFintype
    (fun i : Fin s ↦ ENNReal.ofReal ((1 - (i : ℝ) / s) ^ n - (1 - ((i : ℝ) + 1) / s) ^ n))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ beta_bin_prob_nonneg n s i),
        beta_bin_prob_sum_eq_one n s, ENNReal.ofReal_one])

/-- Definitional unfolding of `betaDiscretizedPMF`. -/
lemma betaDiscretizedPMF_def (n s : ℕ) [NeZero n] [NeZero s] :
    betaDiscretizedPMF n s = PMF.ofFintype
      (fun i : Fin s ↦ ENNReal.ofReal ((1 - (i : ℝ) / s) ^ n - (1 - ((i : ℝ) + 1) / s) ^ n))
      (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ beta_bin_prob_nonneg n s i),
          beta_bin_prob_sum_eq_one n s, ENNReal.ofReal_one]) := by
  rfl

/-- Pointwise evaluation of `betaDiscretizedPMF n s`. -/
@[simp]
lemma betaDiscretizedPMF_apply (n s : ℕ) [NeZero n] [NeZero s] (i : Fin s) :
    betaDiscretizedPMF n s i =
      ENNReal.ofReal ((1 - (i : ℝ) / s) ^ n - (1 - ((i : ℝ) + 1) / s) ^ n) := by
  rfl

/-- Pushing `Beta(1, n)` forward along `discretizeUnit s` yields
`(betaDiscretizedPMF n s).toMeasure`. -/
theorem map_discretizeUnit_betaMeasure (n s : ℕ) [NeZero n] [NeZero s] :
    (ProbabilityTheory.betaMeasure 1 (n : ℝ)).map (discretizeUnit s) =
      (betaDiscretizedPMF n s).toMeasure := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have _ : IsProbabilityMeasure (ProbabilityTheory.betaMeasure 1 (n : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasureBeta one_pos hn_pos
  have _ : NullSingletonClass (ProbabilityTheory.betaMeasure 1 (n : ℝ)) := ⟨fun c ↦
    (Measure.continuousAt_cdf_iff (ProbabilityTheory.betaMeasure 1 (n : ℝ)) c).1
      (TauCeti.Probability.continuous_cdf_betaMeasure one_pos hn_pos).continuousAt⟩
  rw [Measure.ext_iff_singleton]
  intro i
  rw [Measure.map_apply (measurable_discretizeUnit s) (measurableSet_singleton i),
    PMF.toMeasure_apply_singleton (betaDiscretizedPMF n s) i (measurableSet_singleton i),
    betaDiscretizedPMF_apply]
  have hae_eq : (discretizeUnit s ⁻¹' {i} : Set ℝ) =ᵐ[ProbabilityTheory.betaMeasure 1 (n : ℝ)]
      Set.Ioc ((i : ℝ) / s) (((i : ℝ) + 1) / s) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure 1 (n : ℝ),
      Measure.ae_ne (ProbabilityTheory.betaMeasure 1 (n : ℝ)) ((i : ℝ) / s),
      Measure.ae_ne (ProbabilityTheory.betaMeasure 1 (n : ℝ)) (((i : ℝ) + 1) / s)]
      with x hxIoo hx_ne1 hx_ne2
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioc,
      discretizeUnit_eq_iff_of_mem_Ico ⟨hxIoo.1.le, hxIoo.2⟩ i]
    constructor
    · rintro ⟨hle, hlt⟩
      exact ⟨lt_of_le_of_ne hle hx_ne1.symm, hlt.le⟩
    · rintro ⟨hlt, hle⟩
      exact ⟨hlt.le, lt_of_le_of_ne hle hx_ne2⟩
  have hmeas_eq : (ProbabilityTheory.betaMeasure 1 (n : ℝ)) (discretizeUnit s ⁻¹' {i}) =
      (ProbabilityTheory.betaMeasure 1 (n : ℝ)) (Set.Ioc ((i : ℝ) / s) (((i : ℝ) + 1) / s)) :=
    measure_congr hae_eq
  rw [hmeas_eq,
    ← ENNReal.ofReal_toReal (measure_ne_top (ProbabilityTheory.betaMeasure 1 (n : ℝ)) _),
    ← measureReal_def]
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hi_le : (i : ℝ) / s ≤ ((i : ℝ) + 1) / s := by
    gcongr
    linarith
  have hi0 : 0 ≤ (i : ℝ) / s := div_nonneg (Nat.cast_nonneg _) hs_pos.le
  have hi1 : (i : ℝ) / s ≤ 1 := (div_le_one hs_pos).2 (by exact_mod_cast i.isLt.le)
  have hi1_0 : 0 ≤ ((i : ℝ) + 1) / s := by positivity
  have hi1_1 : ((i : ℝ) + 1) / s ≤ 1 :=
    (div_le_one hs_pos).2 (by exact_mod_cast i.isLt)
  rw [TauCeti.Probability.measureReal_Ioc_betaMeasure one_pos hn_pos hi_le,
    TauCeti.regularizedIncompleteBeta_one_left hn_pos hi1_0 hi1_1,
    TauCeti.regularizedIncompleteBeta_one_left hn_pos hi0 hi1]
  congr 1
  have hpow1 : (1 - ((i : ℝ) + 1) / s) ^ (n : ℝ) = (1 - ((i : ℝ) + 1) / s) ^ n :=
    Real.rpow_natCast _ n
  have hpow2 : (1 - (i : ℝ) / s) ^ (n : ℝ) = (1 - (i : ℝ) / s) ^ n :=
    Real.rpow_natCast _ n
  rw [hpow1, hpow2]
  ring

/-- The natural-logarithm Shannon entropy `H_{B|S}` of `Beta(1, n)` discretized onto `Fin s`. -/
def entropyBetaDiscretized (n s : ℕ) [NeZero s] : ℝ :=
  InformationTheory.shannonEntropyReal
    ((ProbabilityTheory.betaMeasure 1 (n : ℝ)).map (discretizeUnit s))

/-- Definitional unfolding of `entropyBetaDiscretized`. -/
lemma entropyBetaDiscretized_def (n s : ℕ) [NeZero s] :
    entropyBetaDiscretized n s = InformationTheory.shannonEntropyReal
      ((ProbabilityTheory.betaMeasure 1 (n : ℝ)).map (discretizeUnit s)) := by
  rfl

/-- `entropyBetaDiscretized n s` equals the PMF Shannon entropy of `betaDiscretizedPMF n s`. -/
theorem entropyBetaDiscretized_eq_pmfShannonEntropyReal
    (n s : ℕ) [NeZero n] [NeZero s] :
    entropyBetaDiscretized n s =
      InformationTheory.pmfShannonEntropyReal (betaDiscretizedPMF n s) := by
  rw [entropyBetaDiscretized_def, map_discretizeUnit_betaMeasure,
    InformationTheory.shannonEntropyReal_toMeasure]

/-- Explicit finite-sum formula for `entropyBetaDiscretized n s`. -/
theorem entropyBetaDiscretized_eq_sum (n s : ℕ) [NeZero n] [NeZero s] :
    entropyBetaDiscretized n s =
      ∑ i : Fin s, Real.negMulLog ((1 - (i : ℝ) / s) ^ n - (1 - ((i : ℝ) + 1) / s) ^ n) := by
  rw [entropyBetaDiscretized_eq_pmfShannonEntropyReal,
    InformationTheory.pmfShannonEntropyReal_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [betaDiscretizedPMF_apply, ENNReal.toReal_ofReal (beta_bin_prob_nonneg n s i)]

/-- At `n = 1`, `Beta(1, 1)` is `Uniform(0, 1)` so `betaDiscretizedPMF 1 s` is the uniform
distribution on `Fin s`. -/
theorem betaDiscretizedPMF_one (s : ℕ) [NeZero s] :
    betaDiscretizedPMF 1 s = PMF.uniformFintype (Fin s) := by
  ext i
  rw [betaDiscretizedPMF_apply, PMF.uniformFintype_apply, Fintype.card_fin]
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
  have hsub : (1 - (i : ℝ) / s) ^ 1 - (1 - ((i : ℝ) + 1) / s) ^ 1 = (s : ℝ)⁻¹ := by
    field_simp [hs_ne]
    ring
  rw [hsub, ENNReal.ofReal_inv_of_pos hs_pos, ENNReal.ofReal_natCast]

/-! ## Section 5: Discretized Beta(1, n) Entropy Bounds (`hbs_thm`, `hbs_err_thm`) -/

/-- Exact value of `H_{B|S}` at `n = 1`: `entropyBetaDiscretized 1 s = Real.log s`. -/
theorem entropyBetaDiscretized_one (s : ℕ) [NeZero s] :
    entropyBetaDiscretized 1 s = Real.log s := by
  rw [entropyBetaDiscretized_eq_pmfShannonEntropyReal, betaDiscretizedPMF_one,
    uniformEntropy_eq_log]

private noncomputable def betaOneDensity (n : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ) * (1 - x) ^ (n - 1)

private noncomputable def binProb (n s : ℕ) (i : Fin s) : ℝ :=
  (1 - (i : ℝ) / s) ^ n - (1 - ((i : ℝ) + 1) / s) ^ n

private noncomputable def binAvg (n s : ℕ) (i : Fin s) : ℝ :=
  (s : ℝ) * binProb n s i

private lemma binProb_pos (n s : ℕ) [NeZero n] [NeZero s] (i : Fin s) :
    0 < binProb n s i := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hi_le : (i : ℝ) + 1 ≤ s := by exact_mod_cast i.isLt
  have h0 : 0 ≤ 1 - ((i : ℝ) + 1) / s := sub_nonneg.mpr ((div_le_one hs_pos).2 hi_le)
  have hlt : 1 - ((i : ℝ) + 1) / s < 1 - (i : ℝ) / s := by
    gcongr
    linarith
  exact sub_pos.mpr (pow_lt_pow_left₀ hlt h0 (NeZero.ne n))

private lemma binAvg_pos (n s : ℕ) [NeZero n] [NeZero s] (i : Fin s) :
    0 < binAvg n s i :=
  mul_pos (Nat.cast_pos.mpr (NeZero.pos s)) (binProb_pos n s i)

private lemma intervalIntegral_betaOneDensity_bin (n s : ℕ) (i : Fin s) :
    ∫ x in ((i : ℝ) / s)..(((i : ℝ) + 1) / s), betaOneDensity n x = binProb n s i := by
  have hderiv : ∀ x, HasDerivAt (fun t : ℝ ↦ -(1 - t) ^ n) (betaOneDensity n x) x := by
    intro x
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hneg := ((hasDerivAt_pow n (1 - x)).comp x hsub).neg
    have heq : (fun t : ℝ ↦ -(1 - t) ^ n) = -(fun x : ℝ ↦ x ^ n) ∘ (1 - ·) := rfl
    rw [heq]
    refine hneg.congr_deriv ?_
    dsimp [betaOneDensity]
    ring
  have hcont : Continuous (betaOneDensity n) :=
    continuous_const.mul ((continuous_const.sub continuous_id).pow (n - 1))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    (hcont.intervalIntegrable _ _)]
  simp [binProb]
  ring

private lemma entropyBetaDiscretized_eq_log_add_avg (n s : ℕ) [NeZero n] [NeZero s] :
    entropyBetaDiscretized n s =
      Real.log s + (1 / (s : ℝ)) * ∑ i : Fin s, Real.negMulLog (binAvg n s i) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
  rw [entropyBetaDiscretized_eq_sum]
  have hterm : ∀ i : Fin s, Real.negMulLog ((1 - (i : ℝ) / s) ^ n - (1 - ((i : ℝ) + 1) / s) ^ n) =
      binProb n s i * Real.log s + (1 / (s : ℝ)) * Real.negMulLog (binAvg n s i) := by
    intro i
    have hprob : (1 - (i : ℝ) / s) ^ n - (1 - ((i : ℝ) + 1) / s) ^ n =
        (1 / (s : ℝ)) * binAvg n s i := by
      simp [binAvg, binProb, hs_ne]
    rw [hprob, Real.negMulLog_mul]
    have hnml : Real.negMulLog (1 / (s : ℝ)) = (1 / (s : ℝ)) * Real.log s := by
      rw [Real.negMulLog, one_div, Real.log_inv]
      ring
    rw [hnml]
    simp only [binAvg]
    field_simp [hs_ne]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hsum1 : ∑ i : Fin s, binProb n s i = 1 := beta_bin_prob_sum_eq_one n s
  rw [hsum1, one_mul]

private lemma betaOneEntropy_eq_sum_bins (n s : ℕ) [NeZero n] [NeZero s] :
    betaOneEntropy n = ∑ i : Fin s,
      ∫ x in ((i : ℝ) / s)..(((i : ℝ) + 1) / s), Real.negMulLog (betaOneDensity n x) := by
  have hn1 : 1 ≤ n := NeZero.one_le
  rw [betaOneEntropy_eq_integral_negMulLog hn1]
  have hcont : Continuous (fun x : ℝ ↦ Real.negMulLog (betaOneDensity n x)) :=
    Real.continuous_negMulLog.comp
      (continuous_const.mul ((continuous_const.sub continuous_id).pow (n - 1)))
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun x : ℝ ↦ Real.negMulLog (betaOneDensity n x)) (μ := volume)
    (a := fun k : ℕ ↦ (k : ℝ) / s) (n := s)
    (fun k _ ↦ hcont.intervalIntegrable _ _)
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  simp only [Nat.cast_zero, zero_div, div_self hs_ne] at hsum
  change ∫ x in (0 : ℝ)..1, Real.negMulLog (betaOneDensity n x) = _
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  rfl

private lemma negMulLog_le_tangent {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    Real.negMulLog u ≤ Real.negMulLog v + (-Real.log v - 1) * (u - v) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp [Real.negMulLog]
    linarith
  · have hdiv := Real.self_sub_one_le_mul_log (div_nonneg hu hv.le)
    rw [Real.log_div hu_pos.ne' hv.ne'] at hdiv
    have hmul := mul_le_mul_of_nonneg_left hdiv hv.le
    have hv_ne : v ≠ 0 := hv.ne'
    have h1 : v * (u / v - 1) = u - v := by field_simp [hv_ne]
    have h2 : v * ((u / v) * (Real.log u - Real.log v)) = u * (Real.log u - Real.log v) := by
      field_simp [hv_ne]
    rw [h1, h2] at hmul
    simp only [Real.negMulLog]
    linarith

/-- Concavity lower bound for the discretized `Beta(1, n)` entropy: for all `n ≥ 1`, `s ≥ 1`,
`Real.log s - Real.log n + (n - 1) / n ≤ entropyBetaDiscretized n s`. -/
theorem log_sub_betaOneEntropy_le_entropyBetaDiscretized (n s : ℕ) [NeZero n] [NeZero s] :
    Real.log s - Real.log n + ((n : ℝ) - 1) / n ≤ entropyBetaDiscretized n s := by
  have hn1 : 1 ≤ n := NeZero.one_le
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hbe : betaOneEntropy n = -Real.log n + ((n : ℝ) - 1) / n := betaOneEntropy_eq hn1
  have hmain : betaOneEntropy n ≤
      (1 / (s : ℝ)) * ∑ i : Fin s, Real.negMulLog (binAvg n s i) := by
    rw [betaOneEntropy_eq_sum_bins n s, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi_le : ((i : ℝ) / s) ≤ ((i : ℝ) + 1) / s := by
      gcongr
      linarith
    have hcont_l : Continuous (fun x : ℝ ↦ Real.negMulLog (betaOneDensity n x)) :=
      Real.continuous_negMulLog.comp
        (continuous_const.mul ((continuous_const.sub continuous_id).pow (n - 1)))
    have hcont_r : Continuous (fun x : ℝ ↦
        Real.negMulLog (binAvg n s i) +
          (-Real.log (binAvg n s i) - 1) * (betaOneDensity n x - binAvg n s i)) :=
      continuous_const.add (continuous_const.mul
        ((continuous_const.mul ((continuous_const.sub continuous_id).pow (n - 1))).sub
          continuous_const))
    have hpt : ∀ x ∈ Set.Icc ((i : ℝ) / s) (((i : ℝ) + 1) / s),
        Real.negMulLog (betaOneDensity n x) ≤
          Real.negMulLog (binAvg n s i) +
            (-Real.log (binAvg n s i) - 1) * (betaOneDensity n x - binAvg n s i) := by
      intro x hx
      have hx1 : x ≤ 1 := hx.2.trans ((div_le_one hs_pos).2 (by exact_mod_cast i.isLt))
      have hd_nn : 0 ≤ betaOneDensity n x :=
        mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (sub_nonneg.mpr hx1) (n - 1))
      exact negMulLog_le_tangent hd_nn (binAvg_pos n s i)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hi_le
      (hcont_l.intervalIntegrable _ _) (hcont_r.intervalIntegrable _ _) hpt
    have hconst_int : ∫ _ in ((i : ℝ) / s)..(((i : ℝ) + 1) / s),
        Real.negMulLog (binAvg n s i) = (1 / (s : ℝ)) * Real.negMulLog (binAvg n s i) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen : ((i : ℝ) + 1) / s - (i : ℝ) / s = 1 / (s : ℝ) := by ring
      rw [hlen]
    have hdiff_int : ∫ x in ((i : ℝ) / s)..(((i : ℝ) + 1) / s),
        (betaOneDensity n x - binAvg n s i) = 0 := by
      have hcont_d : Continuous (betaOneDensity n) :=
        continuous_const.mul ((continuous_const.sub continuous_id).pow (n - 1))
      rw [intervalIntegral.integral_sub (hcont_d.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral_betaOneDensity_bin,
        intervalIntegral.integral_const, smul_eq_mul]
      have hlen : ((i : ℝ) + 1) / s - (i : ℝ) / s = 1 / (s : ℝ) := by ring
      rw [hlen]
      simp [binAvg, hs_pos.ne']
    have hrhs_eq : ∫ x in ((i : ℝ) / s)..(((i : ℝ) + 1) / s),
        (Real.negMulLog (binAvg n s i) +
          (-Real.log (binAvg n s i) - 1) * (betaOneDensity n x - binAvg n s i)) =
        (1 / (s : ℝ)) * Real.negMulLog (binAvg n s i) := by
      have hint_d : IntervalIntegrable
          (fun x : ℝ ↦ (-Real.log (binAvg n s i) - 1) * (betaOneDensity n x - binAvg n s i))
          volume ((i : ℝ) / s) (((i : ℝ) + 1) / s) :=
        (continuous_const.mul
          ((continuous_const.mul ((continuous_const.sub continuous_id).pow (n - 1))).sub
            continuous_const)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) hint_d,
        intervalIntegral.integral_const_mul, hconst_int, hdiff_int, mul_zero, add_zero]
    exact hmono.trans_eq hrhs_eq
  rw [entropyBetaDiscretized_eq_log_add_avg]
  linarith

private lemma monotoneOn_negMulLog_Icc :
    MonotoneOn Real.negMulLog (Set.Icc 0 (Real.exp (-1))) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.exp (-1)))
    Real.continuous_negMulLog.continuousOn ?_ ?_
  · rw [interior_Icc]
    exact Real.differentiableOn_negMulLog.mono fun x hx ↦ hx.1.ne'
  · intro x hx
    rw [interior_Icc] at hx
    rw [Real.deriv_negMulLog hx.1.ne']
    have hlog : Real.log x ≤ -1 := by
      have := Real.log_le_log hx.1 hx.2.le
      simpa using this
    linarith

private lemma antitoneOn_negMulLog_Ici :
    AntitoneOn Real.negMulLog (Set.Ici (Real.exp (-1))) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici (Real.exp (-1)))
    Real.continuous_negMulLog.continuousOn ?_ ?_
  · rw [interior_Ici]
    exact Real.differentiableOn_negMulLog.mono fun x hx ↦ (lt_trans (Real.exp_pos _) hx).ne'
  · intro x hx
    rw [interior_Ici] at hx
    rw [Real.deriv_negMulLog (lt_trans (Real.exp_pos _) hx).ne']
    have hlog : -1 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx.le
      simpa using this
    linarith

private noncomputable def negMulLogUp (y : ℝ) : ℝ :=
  Real.negMulLog (min y (Real.exp (-1)))

private noncomputable def negMulLogDown (y : ℝ) : ℝ :=
  Real.negMulLog (max y (Real.exp (-1)))

private lemma negMulLog_eq_up_add_down_sub (y : ℝ) :
    Real.negMulLog y = negMulLogUp y + negMulLogDown y - Real.exp (-1) := by
  have hexp : Real.negMulLog (Real.exp (-1)) = Real.exp (-1) := by
    simp [Real.negMulLog]
  rcases le_total y (Real.exp (-1)) with hy | hy
  · simp [negMulLogUp, negMulLogDown, min_eq_left hy, max_eq_right hy, hexp]
  · simp [negMulLogUp, negMulLogDown, min_eq_right hy, max_eq_left hy, hexp]

private lemma monotoneOn_negMulLogUp : MonotoneOn negMulLogUp (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  refine monotoneOn_negMulLog_Icc ?_ ?_ (min_le_min_right _ hxy)
  · exact ⟨le_min hx (Real.exp_pos _).le, min_le_right _ _⟩
  · exact ⟨le_min hy (Real.exp_pos _).le, min_le_right _ _⟩

private lemma antitoneOn_negMulLogDown : AntitoneOn negMulLogDown (Set.Ici (0 : ℝ)) := by
  intro x _ y _ hxy
  exact antitoneOn_negMulLog_Ici (le_max_right _ _) (le_max_right _ _) (max_le_max_right _ hxy)

private lemma antitoneOn_betaOneDensity (n : ℕ) :
    AntitoneOn (betaOneDensity n) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  simp only [betaOneDensity]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  exact pow_le_pow_left₀ (sub_nonneg.mpr hy.2) (sub_le_sub_left hxy 1) (n - 1)

/-- Explicit upper bound for the discretization approximation error: for all `n ≥ 1`, `s ≥ 1`,
`entropyBetaDiscretized n s - (Real.log s - Real.log n + (n - 1) / n) ≤`
`(n * Real.log n + 2 * Real.exp (-1)) / s`. -/
theorem entropyBetaDiscretized_sub_approx_le_exp (n s : ℕ) [NeZero n] [NeZero s] :
    entropyBetaDiscretized n s - (Real.log s - Real.log n + ((n : ℝ) - 1) / n) ≤
      ((n : ℝ) * Real.log n + 2 * Real.exp (-1)) / s := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hs_ne : (s : ℝ) ≠ 0 := hs_pos.ne'
  rcases eq_or_lt_of_le (NeZero.one_le (n := n)) with hn1 | hn2
  · have hn_eq : n = 1 := hn1.symm
    subst hn_eq
    rw [entropyBetaDiscretized_one]
    simp only [Nat.cast_one, Real.log_one, sub_zero, zero_div, add_zero, sub_self, one_mul]
    positivity
  have hbe : -Real.log n + ((n : ℝ) - 1) / n = betaOneEntropy n :=
    (betaOneEntropy_eq NeZero.one_le).symm
  have hdiff_eq : entropyBetaDiscretized n s - (Real.log s - Real.log n + ((n : ℝ) - 1) / n) =
      ∑ i : Fin s, ∫ x in ((i : ℝ) / s)..(((i : ℝ) + 1) / s),
        (Real.negMulLog (binAvg n s i) - Real.negMulLog (betaOneDensity n x)) := by
    rw [show Real.log s - Real.log n + ((n : ℝ) - 1) / n = Real.log s + betaOneEntropy n by
      linarith [hbe]]
    rw [entropyBetaDiscretized_eq_log_add_avg, betaOneEntropy_eq_sum_bins n s]
    have hrearr :
        Real.log s + (1 / (s : ℝ)) * ∑ i : Fin s, Real.negMulLog (binAvg n s i) -
            (Real.log s + ∑ i : Fin s, ∫ x in ((i : ℝ) / s)..(((i : ℝ) + 1) / s),
              Real.negMulLog (betaOneDensity n x)) =
          ∑ i : Fin s, ((1 / (s : ℝ)) * Real.negMulLog (binAvg n s i) -
            ∫ x in ((i : ℝ) / s)..(((i : ℝ) + 1) / s), Real.negMulLog (betaOneDensity n x)) := by
      rw [Finset.mul_sum, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    rw [hrearr]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcont : Continuous (fun x : ℝ ↦ Real.negMulLog (betaOneDensity n x)) :=
      Real.continuous_negMulLog.comp
        (continuous_const.mul ((continuous_const.sub continuous_id).pow (n - 1)))
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul]
    have hlen : ((i : ℝ) + 1) / s - (i : ℝ) / s = 1 / (s : ℝ) := by ring
    rw [hlen]
  rw [hdiff_eq]
  have hbin_le : ∀ i : Fin s,
      ∫ x in ((i : ℝ) / s)..(((i : ℝ) + 1) / s),
          (Real.negMulLog (binAvg n s i) - Real.negMulLog (betaOneDensity n x)) ≤
        (1 / (s : ℝ)) * ((negMulLogUp (betaOneDensity n ((i : ℝ) / s)) -
            negMulLogUp (betaOneDensity n (((i : ℝ) + 1) / s))) +
          (negMulLogDown (betaOneDensity n (((i : ℝ) + 1) / s)) -
            negMulLogDown (betaOneDensity n ((i : ℝ) / s)))) := by
    intro i
    have hi0 : (0 : ℝ) ≤ (i : ℝ) / s := div_nonneg (Nat.cast_nonneg _) hs_pos.le
    have hi_le : (i : ℝ) / s ≤ ((i : ℝ) + 1) / s := by
      gcongr
      linarith
    have hi1 : ((i : ℝ) + 1) / s ≤ 1 := (div_le_one hs_pos).2 (by exact_mod_cast i.isLt)
    have hlo_mem : ((i : ℝ) + 1) / s ∈ Set.Icc (0 : ℝ) 1 := ⟨hi0.trans hi_le, hi1⟩
    have hhi_mem : (i : ℝ) / s ∈ Set.Icc (0 : ℝ) 1 := ⟨hi0, hi_le.trans hi1⟩
    have hanti := antitoneOn_betaOneDensity n
    have havg_bounds :
        betaOneDensity n (((i : ℝ) + 1) / s) ≤ binAvg n s i ∧
          binAvg n s i ≤ betaOneDensity n ((i : ℝ) / s) := by
      have hcont_d : Continuous (betaOneDensity n) :=
        continuous_const.mul ((continuous_const.sub continuous_id).pow (n - 1))
      have hlo_int : ∫ _ in ((i : ℝ) / s)..(((i : ℝ) + 1) / s),
            betaOneDensity n (((i : ℝ) + 1) / s) ≤ binProb n s i := by
        rw [← intervalIntegral_betaOneDensity_bin n s i]
        refine intervalIntegral.integral_mono_on hi_le (continuous_const.intervalIntegrable _ _)
          (hcont_d.intervalIntegrable _ _) fun x hx ↦ ?_
        exact hanti ⟨hi0.trans hx.1, hx.2.trans hi1⟩ hlo_mem hx.2
      have hhi_int : binProb n s i ≤ ∫ _ in ((i : ℝ) / s)..(((i : ℝ) + 1) / s),
            betaOneDensity n ((i : ℝ) / s) := by
        rw [← intervalIntegral_betaOneDensity_bin n s i]
        refine intervalIntegral.integral_mono_on hi_le (hcont_d.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun x hx ↦ ?_
        exact hanti hhi_mem ⟨hi0.trans hx.1, hx.2.trans hi1⟩ hx.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at hlo_int hhi_int
      have hlen : ((i : ℝ) + 1) / s - (i : ℝ) / s = 1 / (s : ℝ) := by ring
      rw [hlen] at hlo_int hhi_int
      constructor
      · have hmul := mul_le_mul_of_nonneg_left hlo_int hs_pos.le
        simpa [binAvg, hs_ne] using hmul
      · have hmul := mul_le_mul_of_nonneg_left hhi_int hs_pos.le
        simpa [binAvg, hs_ne] using hmul
    have hu_nn : 0 ≤ betaOneDensity n (((i : ℝ) + 1) / s) :=
      mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (sub_nonneg.mpr hi1) (n - 1))
    have hv_nn : 0 ≤ betaOneDensity n ((i : ℝ) / s) :=
      mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (sub_nonneg.mpr (hi_le.trans hi1)) (n - 1))
    have havg_nn : 0 ≤ binAvg n s i := (binAvg_pos n s i).le
    have hpt : ∀ x ∈ Set.Icc ((i : ℝ) / s) (((i : ℝ) + 1) / s),
        Real.negMulLog (binAvg n s i) - Real.negMulLog (betaOneDensity n x) ≤
          (negMulLogUp (betaOneDensity n ((i : ℝ) / s)) -
              negMulLogUp (betaOneDensity n (((i : ℝ) + 1) / s))) +
            (negMulLogDown (betaOneDensity n (((i : ℝ) + 1) / s)) -
              negMulLogDown (betaOneDensity n ((i : ℝ) / s))) := by
      intro x hx
      have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hi0.trans hx.1, hx.2.trans hi1⟩
      have hx_nn : 0 ≤ betaOneDensity n x :=
        mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (sub_nonneg.mpr hx_mem.2) (n - 1))
      have hfx_bounds :
          betaOneDensity n (((i : ℝ) + 1) / s) ≤ betaOneDensity n x ∧
            betaOneDensity n x ≤ betaOneDensity n ((i : ℝ) / s) :=
        ⟨hanti hx_mem hlo_mem hx.2, hanti hhi_mem hx_mem hx.1⟩
      have hup1 : negMulLogUp (binAvg n s i) ≤ negMulLogUp (betaOneDensity n ((i : ℝ) / s)) :=
        monotoneOn_negMulLogUp havg_nn hv_nn havg_bounds.2
      have hup2 : negMulLogUp (betaOneDensity n (((i : ℝ) + 1) / s)) ≤
          negMulLogUp (betaOneDensity n x) :=
        monotoneOn_negMulLogUp hu_nn hx_nn hfx_bounds.1
      have hdn1 : negMulLogDown (binAvg n s i) ≤
          negMulLogDown (betaOneDensity n (((i : ℝ) + 1) / s)) :=
        antitoneOn_negMulLogDown hu_nn havg_nn havg_bounds.1
      have hdn2 : negMulLogDown (betaOneDensity n ((i : ℝ) / s)) ≤
          negMulLogDown (betaOneDensity n x) :=
        antitoneOn_negMulLogDown hx_nn hv_nn hfx_bounds.2
      rw [negMulLog_eq_up_add_down_sub (binAvg n s i),
        negMulLog_eq_up_add_down_sub (betaOneDensity n x)]
      linarith
    have hcont_l : Continuous (fun x : ℝ ↦
        Real.negMulLog (binAvg n s i) - Real.negMulLog (betaOneDensity n x)) :=
      continuous_const.sub (Real.continuous_negMulLog.comp
        (continuous_const.mul ((continuous_const.sub continuous_id).pow (n - 1))))
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hi_le
      (hcont_l.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hlen : ((i : ℝ) + 1) / s - (i : ℝ) / s = 1 / (s : ℝ) := by ring
    rwa [hlen] at hmono
  calc
    ∑ i : Fin s, ∫ x in ((i : ℝ) / s)..(((i : ℝ) + 1) / s),
        (Real.negMulLog (binAvg n s i) - Real.negMulLog (betaOneDensity n x))
      ≤ ∑ i : Fin s, (1 / (s : ℝ)) * ((negMulLogUp (betaOneDensity n ((i : ℝ) / s)) -
            negMulLogUp (betaOneDensity n (((i : ℝ) + 1) / s))) +
          (negMulLogDown (betaOneDensity n (((i : ℝ) + 1) / s)) -
            negMulLogDown (betaOneDensity n ((i : ℝ) / s)))) :=
        Finset.sum_le_sum fun i _ ↦ hbin_le i
    _ = (1 / (s : ℝ)) *
          ((∑ i : Fin s, (negMulLogUp (betaOneDensity n ((i : ℝ) / s)) -
              negMulLogUp (betaOneDensity n (((i : ℝ) + 1) / s)))) +
            (∑ i : Fin s, (negMulLogDown (betaOneDensity n (((i : ℝ) + 1) / s)) -
              negMulLogDown (betaOneDensity n ((i : ℝ) / s))))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = (1 / (s : ℝ)) *
          ((negMulLogUp (betaOneDensity n 0) - negMulLogUp (betaOneDensity n 1)) +
            (negMulLogDown (betaOneDensity n 1) - negMulLogDown (betaOneDensity n 0))) := by
        congr 1
        have hup_sum : ∑ i : Fin s, (negMulLogUp (betaOneDensity n ((i : ℝ) / s)) -
            negMulLogUp (betaOneDensity n (((i : ℝ) + 1) / s))) =
            negMulLogUp (betaOneDensity n 0) - negMulLogUp (betaOneDensity n 1) := by
          rw [Fin.sum_univ_eq_sum_range (fun k ↦ negMulLogUp (betaOneDensity n ((k : ℝ) / s)) -
            negMulLogUp (betaOneDensity n (((k : ℝ) + 1) / s)))]
          have heq : ∀ k ∈ Finset.range s,
              negMulLogUp (betaOneDensity n ((k : ℝ) / s)) -
                  negMulLogUp (betaOneDensity n (((k : ℝ) + 1) / s)) =
                negMulLogUp (betaOneDensity n ((k : ℝ) / s)) -
                  negMulLogUp (betaOneDensity n (((k + 1 : ℕ) : ℝ) / s)) := by
            intro k _
            push_cast
            rfl
          rw [Finset.sum_congr rfl heq,
            Finset.sum_range_sub' (fun k : ℕ ↦ negMulLogUp (betaOneDensity n ((k : ℝ) / s))) s]
          simp [hs_ne]
        have hdn_sum : ∑ i : Fin s, (negMulLogDown (betaOneDensity n (((i : ℝ) + 1) / s)) -
            negMulLogDown (betaOneDensity n ((i : ℝ) / s))) =
            negMulLogDown (betaOneDensity n 1) - negMulLogDown (betaOneDensity n 0) := by
          rw [Fin.sum_univ_eq_sum_range (fun k ↦
            negMulLogDown (betaOneDensity n (((k : ℝ) + 1) / s)) -
            negMulLogDown (betaOneDensity n ((k : ℝ) / s)))]
          have heq : ∀ k ∈ Finset.range s,
              negMulLogDown (betaOneDensity n (((k : ℝ) + 1) / s)) -
                  negMulLogDown (betaOneDensity n ((k : ℝ) / s)) =
                negMulLogDown (betaOneDensity n (((k + 1 : ℕ) : ℝ) / s)) -
                  negMulLogDown (betaOneDensity n ((k : ℝ) / s)) := by
            intro k _
            push_cast
            rfl
          rw [Finset.sum_congr rfl heq,
            Finset.sum_range_sub (fun k : ℕ ↦ negMulLogDown (betaOneDensity n ((k : ℝ) / s))) s]
          simp [hs_ne]
        rw [hup_sum, hdn_sum]
    _ = ((n : ℝ) * Real.log n + 2 * Real.exp (-1)) / s := by
        have hnm1 : n - 1 ≠ 0 := by omega
        have hf0 : betaOneDensity n 0 = n := by simp [betaOneDensity]
        have hf1 : betaOneDensity n 1 = 0 := by simp [betaOneDensity, zero_pow hnm1]
        have hexp_lt : Real.exp (-1) < (n : ℝ) := by
          have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
          have h2 : (1 : ℝ) ≤ n := by exact_mod_cast (NeZero.pos n)
          exact h1.trans_le h2
        rw [hf0, hf1]
        simp only [negMulLogUp, negMulLogDown, min_eq_right hexp_lt.le,
          min_eq_left (Real.exp_pos (-1 : ℝ)).le, max_eq_right (Real.exp_pos (-1 : ℝ)).le,
          max_eq_left hexp_lt.le, Real.negMulLog_zero]
        simp only [Real.negMulLog, Real.log_exp]
        ring

private lemma exp_neg_one_le_log_two : Real.exp (-1) ≤ Real.log 2 := by
  have hexp_gt : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have h1 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt zero_lt_two hexp_gt
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  exact (h1.trans_le h2).le

/-- Explicit `2 * n * Real.log n / s` discretization error bound for `2 ≤ n`, `1 ≤ s`. -/
theorem entropyBetaDiscretized_sub_approx_le {n s : ℕ} [NeZero n] [NeZero s] (hn : 2 ≤ n) :
    entropyBetaDiscretized n s - (Real.log s - Real.log n + ((n : ℝ) - 1) / n) ≤
      2 * ((n : ℝ) * Real.log n / s) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_le : Real.log 2 ≤ Real.log n := Real.log_le_log zero_lt_two hn_ge2
  have hexp_le : 2 * Real.exp (-1) ≤ (n : ℝ) * Real.log n := by
    have h1 : 2 * Real.exp (-1) ≤ 2 * Real.log 2 := by linarith [exp_neg_one_le_log_two]
    have h2 : 2 * Real.log 2 ≤ (n : ℝ) * Real.log n :=
      mul_le_mul hn_ge2 hlog_le (Real.log_nonneg one_le_two) (by positivity)
    exact h1.trans h2
  have hbase := entropyBetaDiscretized_sub_approx_le_exp n s
  have hdiv :
      ((n : ℝ) * Real.log n + 2 * Real.exp (-1)) / s ≤ 2 * ((n : ℝ) * Real.log n / s) := by
    have hnum : (n : ℝ) * Real.log n + 2 * Real.exp (-1) ≤ 2 * ((n : ℝ) * Real.log n) := by
      linarith
    calc
      ((n : ℝ) * Real.log n + 2 * Real.exp (-1)) / s ≤ (2 * ((n : ℝ) * Real.log n)) / s :=
        div_le_div_of_nonneg_right hnum hs_pos.le
      _ = 2 * ((n : ℝ) * Real.log n / s) := by ring
  exact hbase.trans hdiv

/-- Absolute-value discretization error bound when `2 ≤ n` and `1 ≤ s`. -/
theorem abs_entropyBetaDiscretized_sub_approx_le {n s : ℕ} [NeZero n] [NeZero s] (hn : 2 ≤ n) :
    |entropyBetaDiscretized n s - (Real.log s - Real.log n + ((n : ℝ) - 1) / n)| ≤
      2 * ((n : ℝ) * Real.log n / s) := by
  have hlo : 0 ≤ entropyBetaDiscretized n s - (Real.log s - Real.log n + ((n : ℝ) - 1) / n) :=
    sub_nonneg.mpr (log_sub_betaOneEntropy_le_entropyBetaDiscretized n s)
  rw [abs_of_nonneg hlo]
  exact entropyBetaDiscretized_sub_approx_le hn

/-! ### Bit-unit versions, asymptotics, and non-vacuity -/

/-- Binary (bits) entropy of `betaDiscretizedPMF n s` equals
`entropyBetaDiscretized n s / log 2`. -/
theorem pmfEntropyBase_two_betaDiscretizedPMF_eq (n s : ℕ) [NeZero n] [NeZero s] :
    InformationTheory.pmfEntropyBase 2 (betaDiscretizedPMF n s) =
      entropyBetaDiscretized n s / Real.log 2 := by
  rw [InformationTheory.pmfEntropyBase_def, ← InformationTheory.pmfShannonEntropyReal_def,
    entropyBetaDiscretized_eq_pmfShannonEntropyReal, Nat.cast_ofNat]

/-- Exact binary entropy of `betaDiscretizedPMF 1 s`. -/
theorem pmfEntropyBase_two_betaDiscretizedPMF_one (s : ℕ) [NeZero s] :
    InformationTheory.pmfEntropyBase 2 (betaDiscretizedPMF 1 s) = Real.log s / Real.log 2 := by
  rw [pmfEntropyBase_two_betaDiscretizedPMF_eq, entropyBetaDiscretized_one]

/-- Binary-unit concavity lower bound for `H_{B|S}`. -/
theorem approx_div_log_two_le_pmfEntropyBase_two (n s : ℕ) [NeZero n] [NeZero s] :
    (Real.log s - Real.log n + ((n : ℝ) - 1) / n) / Real.log 2 ≤
      InformationTheory.pmfEntropyBase 2 (betaDiscretizedPMF n s) := by
  rw [pmfEntropyBase_two_betaDiscretizedPMF_eq]
  exact div_le_div_of_nonneg_right (log_sub_betaOneEntropy_le_entropyBetaDiscretized n s)
    (Real.log_pos one_lt_two).le

/-- Binary-unit approximation error upper bound for `2 ≤ n`, `1 ≤ s`. -/
theorem pmfEntropyBase_two_sub_approx_le {n s : ℕ} [NeZero n] [NeZero s] (hn : 2 ≤ n) :
    InformationTheory.pmfEntropyBase 2 (betaDiscretizedPMF n s) -
        (Real.log s - Real.log n + ((n : ℝ) - 1) / n) / Real.log 2 ≤
      2 * ((n : ℝ) * Real.log n / s) / Real.log 2 := by
  rw [pmfEntropyBase_two_betaDiscretizedPMF_eq, ← sub_div]
  exact div_le_div_of_nonneg_right (entropyBetaDiscretized_sub_approx_le hn)
    (Real.log_pos one_lt_two).le

/-- Joint asymptotic `O(n ln n / s)` discretization error bound as `(n, s) → ∞`. -/
theorem entropyBetaDiscretized_error_isBigO_atTop :
    (fun p : ℕ × ℕ ↦
        if h : 1 ≤ p.1 ∧ 1 ≤ p.2 then
          have : NeZero p.1 := ⟨Nat.ne_of_gt h.1⟩
          have : NeZero p.2 := ⟨Nat.ne_of_gt h.2⟩
          entropyBetaDiscretized p.1 p.2 -
            (Real.log p.2 - Real.log p.1 + ((p.1 : ℝ) - 1) / p.1)
        else 0) =O[Filter.atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * Real.log p.1 / p.2) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  rw [Filter.eventually_atTop]
  refine ⟨(2, 1), fun p hp ↦ ?_⟩
  have hn : 2 ≤ p.1 := hp.1
  have hs : 1 ≤ p.2 := hp.2
  split_ifs with h1
  · have : NeZero p.1 := ⟨by omega⟩
    have : NeZero p.2 := ⟨by omega⟩
    have hbound := abs_entropyBetaDiscretized_sub_approx_le (n := p.1) (s := p.2) hn
    have hnorm_rhs : 0 ≤ (p.1 : ℝ) * Real.log p.1 / p.2 := by
      have h1n : (1 : ℝ) ≤ p.1 := by exact_mod_cast (by omega : 1 ≤ p.1)
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1n)) (Nat.cast_nonneg _)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnorm_rhs] using hbound
  · exfalso
    exact h1 ⟨by omega, hs⟩

/-- Fixed-`n` asymptotic `O(n ln n / s)` error bound as `s → ∞` for `2 ≤ n`. -/
theorem entropyBetaDiscretized_error_isBigO_fixed_n {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (fun s : ℕ ↦
        if hs : 1 ≤ s then
          have : NeZero s := ⟨Nat.ne_of_gt hs⟩
          entropyBetaDiscretized n s - (Real.log s - Real.log n + ((n : ℝ) - 1) / n)
        else 0) =O[Filter.atTop]
      (fun s : ℕ ↦ (n : ℝ) * Real.log n / s) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun s hs ↦ ?_⟩
  split_ifs with hs1
  · have : NeZero s := ⟨by omega⟩
    have hbound := abs_entropyBetaDiscretized_sub_approx_le (n := n) (s := s) hn
    have hnorm_rhs : 0 ≤ (n : ℝ) * Real.log n / s := by
      have h1n : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1n)) (Nat.cast_nonneg _)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnorm_rhs] using hbound
  · exact absurd hs hs1

/-- Concrete non-vacuity witness at `n = 10` and `s = 2 ^ 10`: the discretized entropy is
strictly positive and satisfies both the concavity lower bound and the explicit `2 n ln n / s`
approximation error bound (`< 1 / 10`). -/
theorem betaDiscretization_nonvacuity :
    let n := 10
    let s := 2 ^ 10
    Real.log (s : ℕ) - Real.log (n : ℕ) + ((n : ℝ) - 1) / n ≤ entropyBetaDiscretized n s ∧
      entropyBetaDiscretized n s - (Real.log (s : ℕ) - Real.log (n : ℕ) + ((n : ℝ) - 1) / n) ≤
        2 * ((n : ℝ) * Real.log n / s) ∧
      entropyBetaDiscretized n s - (Real.log (s : ℕ) - Real.log (n : ℕ) + ((n : ℝ) - 1) / n) <
        1 / 10 ∧
      0 < entropyBetaDiscretized n s := by
  have hn : 2 ≤ (10 : ℕ) := by decide
  have hlo := log_sub_betaOneEntropy_le_entropyBetaDiscretized 10 (2 ^ 10)
  have hhi := entropyBetaDiscretized_sub_approx_le (n := 10) (s := 2 ^ 10) hn
  have hlog10_lt : Real.log 10 < 4 := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hpow : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
      pow_lt_pow_left₀ hexp1 (by positivity) (by norm_num)
    have hexp4 : (10 : ℝ) < Real.exp 4 := by
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      norm_num at hpow ⊢
      linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).2 hexp4
  have hlog_s_ge : (5 : ℝ) ≤ Real.log 1024 := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have heq : Real.log 1024 = 10 * Real.log 2 := by
      rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith
  have hs_cast : ((2 ^ 10 : ℕ) : ℝ) = 1024 := by norm_num
  have hn_cast : ((10 : ℕ) : ℝ) = 10 := by norm_num
  dsimp only
  rw [hs_cast, hn_cast] at hlo hhi ⊢
  refine ⟨hlo, hhi, ?_, ?_⟩
  · have hbound : 2 * (10 * Real.log 10 / 1024) < 1 / 10 := by linarith
    exact hhi.trans_lt hbound
  · have hpos : 0 < Real.log 1024 - Real.log 10 + (10 - 1) / 10 := by linarith
    exact hpos.trans_le hlo

end Papers.arxiv_2409_02852

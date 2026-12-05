module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristomenis Tsopelakos, Olgica Milenkovic,
   "Multiple sequences Prophet Inequality Under Observation Constraints", arXiv:2402.02059v1,
   https://arxiv.org/abs/2402.02059. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.OptimalStopping.ProphetInequality
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.CDF
public import Papers.arxiv_2402_02059.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Maximization Problem and Continuous-Relaxation Rounding Error

This module formalizes the sample-allocation maximization problem, its continuous relaxation on
the capped simplex in Euclidean space, the integer-rounded subproblem, and the Lipschitz-type
approximation-cost guarantee under standard Lean axioms for `arXiv:2402.02059v1`.

Given `M` independent sequences of length `n` of non-negative absolutely continuous random
variables with probability densities `f_i` and cumulative distribution functions `F_i`, and a
per-step observation budget `K`, choosing sample counts `n_1, ..., n_M` to maximize the sum of
expected sample maxima leads to three coupled optimization problems:
* the exact integer allocation problem over `{m : Fin M → ℕ | (∀ i, m i ≤ n) ∧ ∑ i, m i = K * n}`;
* the continuous relaxation over the compact convex domain
  `domainD M K = {c ∈ ℝ^M | (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ ∑ i, c i = K}` in `EuclideanSpace ℝ (Fin M)`;
* the localized integer rounding problem restricting each coordinate `m i` to
  `⌊cHat i * n⌋ ≤ m i ≤ ⌈cHat i * n⌉` subject to `∑ i, m i = K * n`.

## Main definitions

* `Papers.arxiv_2402_02059.IsNonnegDensity`: predicate characterizing a non-negative probability
  density supported on `[0, ∞)`.
* `Papers.arxiv_2402_02059.densityMeasure`, `Papers.arxiv_2402_02059.densityCDF`: the measure
  on `ℝ` induced via `MeasureTheory.Measure.withDensity` on `[0, ∞)` and its cumulative
  distribution function via `ProbabilityTheory.cdf`.
* `Papers.arxiv_2402_02059.maxOrderDensity`: density `m * F(x)^{m - 1} * f(x)` of the maximum of
  `m` independent draws.
* `Papers.arxiv_2402_02059.singleH`, `Papers.arxiv_2402_02059.objH`: discrete sample-maximum
  objective `H(n_1, ..., n_M)`.
* `Papers.arxiv_2402_02059.singleG`, `Papers.arxiv_2402_02059.objG`: continuous relaxation
  objective `G(c_1, ..., c_M)` on `EuclideanSpace ℝ (Fin M)`.
* `Papers.arxiv_2402_02059.domainD`, `Papers.arxiv_2402_02059.feasibleP1`,
  `Papers.arxiv_2402_02059.feasibleP3`: feasible sets of the continuous relaxation, exact
  integer problem, and localized rounding problem.
* `Papers.arxiv_2402_02059.approxCost`, `Papers.arxiv_2402_02059.roundingError`,
  `Papers.arxiv_2402_02059.maxGradNormOn`, `Papers.arxiv_2402_02059.maxGradNorm`:
  approximation cost `C`, Euclidean rounding error `e`, and gradient-norm suprema.

## Main results

* `Papers.arxiv_2402_02059.isProbabilityMeasure_densityMeasure`,
  `Papers.arxiv_2402_02059.densityCDF_eq_integral_Ioc`,
  `Papers.arxiv_2402_02059.hasDerivAt_densityCDF_of_continuousAt`,
  `Papers.arxiv_2402_02059.seqMaxReward_eq_singleH`,
  `Papers.arxiv_2402_02059.sum_seqMaxReward_eq_objH`: measure-theoretic bridge from Eq. `(6)`
  (`\eqref{sxh}`, `seqMaxReward`, `BudgetSet`) to Problem `P_1` (`singleH`, `objH`, `feasibleP1`).
* `Papers.arxiv_2402_02059.objG_scaleVec_eq_objH`: exact agreement `G(n_1/n, ..., n_M/n) =
  H(n_1, ..., n_M)` for `n ≥ 1`.
* `Papers.arxiv_2402_02059.isCompact_domainD`, `Papers.arxiv_2402_02059.convex_domainD`,
  `Papers.arxiv_2402_02059.domainD_nonempty_iff`: compactness, convexity, and nonemptiness of the
  continuous feasible set.
* `Papers.arxiv_2402_02059.feasibleP3_nonempty`, `Papers.arxiv_2402_02059.card_feasibleP3_le`:
  every continuous feasible allocation `cHat ∈ domainD M K` admits a valid integer rounding in
  `feasibleP3 M n K cHat`, and the search space has size at most `2 ^ M`.
* `Papers.arxiv_2402_02059.exists_isMaxOn_feasibleP1`,
  `Papers.arxiv_2402_02059.exists_isMaxOn_domainD_of_differentiableAt`,
  `Papers.arxiv_2402_02059.exists_isMaxOn_feasibleP3`: existence of optimal solutions for all
  three problems.
* `Papers.arxiv_2402_02059.approxCost_le_maxGradNormOn_mul_err`,
  `Papers.arxiv_2402_02059.approxCost_le_maxGradNorm_mul_err`: the approximation-cost bound
  `C ≤ Q * e` on any convex subset `S ⊆ domainD M K` containing `cHat` and `scaleVec n nCheck`.
* `Papers.arxiv_2402_02059.roundingError_le_sqrt_div`,
  `Papers.arxiv_2402_02059.tendsto_roundingError_atTop_zero`,
  `Papers.arxiv_2402_02059.tendsto_approxCost_atTop_zero`: `O(1 / n)` coordinate and Euclidean
  rounding bounds and asymptotic vanishing as `n → ∞`.

## Source correspondence

* Section IV, preamble and Problem `P_1` (lines 283–303): `IsNonnegDensity`, `densityMeasure`,
  `densityCDF`, `hasDerivAt_densityCDF_of_continuousAt`, `maxOrderDensity`, `singleH`, `objH`,
  `seqMaxReward_eq_singleH`, `sum_seqMaxReward_eq_objH`, `feasibleP1`, `card_feasibleP1_le`.
* Section IV.A, Problems `P_2` and `P_3` (lines 304–334): `singleG`, `objG`, `domainD`, `scaleVec`,
  `feasibleP3`, `feasibleP3_nonempty`, `card_feasibleP3_le`,
  `exists_isMaxOn_domainD_of_differentiableAt`, `exists_isMaxOn_feasibleP3`.
* Section IV.B, Theorem IV.1 (`\ref{prp1}`) and Remark (lines 335–394): `approxCost`,
  `roundingError`, `maxGradNormOn`, `maxGradNorm`, `objG_scaleVec_eq_objH`,
  `approxCost_le_maxGradNormOn_mul_err`, `approxCost_le_maxGradNorm_mul_err`,
  `scaleVec_mem_Icc_of_mem_feasibleP3`, `roundingError_le_sqrt_div`,
  `approxCost_le_maxGradNormOn_mul_sqrt_div`, `tendsto_roundingError_atTop_zero`,
  `tendsto_approxCost_atTop_zero`.

## Formalization notes

See `Papers/arxiv_2402_02059/Errata.lean` and `Papers/arxiv_2402_02059/README.md`
(`## Formalization Notes` and `## Refuted Key Results`) for boundary discontinuity and `O(n)`
gradient growth at `c_i = 0` affecting the Section IV.B Remark (lines 389–393), and for the
Section IV.D convex Blom objective (Eq. `(33)`) and omitted `- 0.25 / n` shift in Eq. `(34)`
(`\eqref{hc2}`).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Gradient

namespace Papers.arxiv_2402_02059

/-! ### Probability Densities, CDFs, and Order-Statistic Densities on `[0, ∞)` -/

/-- A real-valued function `f` is a non-negative probability density on `[0, ∞)` if it is
pointwise non-negative on `[0, ∞)`, integrable on `[0, ∞)`, and has unit integral over `[0, ∞)`. -/
def IsNonnegDensity (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ x → 0 ≤ f x) ∧ IntegrableOn f (Ici 0) ∧ ∫ x in Ici (0 : ℝ), f x = 1

theorem isNonnegDensity_def (f : ℝ → ℝ) :
    IsNonnegDensity f =
      ((∀ x, 0 ≤ x → 0 ≤ f x) ∧ IntegrableOn f (Ici 0) ∧ ∫ x in Ici (0 : ℝ), f x = 1) := by
  delta IsNonnegDensity; rfl

@[simp, grind =]
theorem isNonnegDensity_iff {f : ℝ → ℝ} :
    IsNonnegDensity f ↔
      (∀ x, 0 ≤ x → 0 ≤ f x) ∧ IntegrableOn f (Ici 0) ∧ ∫ x in Ici (0 : ℝ), f x = 1 :=
  isNonnegDensity_def f ▸ Iff.rfl

theorem IsNonnegDensity.nonneg {f : ℝ → ℝ} (hf : IsNonnegDensity f) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := hf.1 x hx

theorem IsNonnegDensity.integrableOn {f : ℝ → ℝ} (hf : IsNonnegDensity f) :
    IntegrableOn f (Ici 0) := hf.2.1

theorem IsNonnegDensity.integral_eq_one {f : ℝ → ℝ} (hf : IsNonnegDensity f) :
    ∫ x in Ici (0 : ℝ), f x = 1 := hf.2.2

/-- Measure on `ℝ` supported on `[0, ∞)` with Lebesgue density `f`. -/
noncomputable def densityMeasure (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ici (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (f x))

theorem densityMeasure_def (f : ℝ → ℝ) :
    densityMeasure f =
      (volume.restrict (Ici (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  delta densityMeasure; rfl

/-- If `f` is a non-negative probability density on `[0, ∞)`, then `densityMeasure f` is a
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_densityMeasure {f : ℝ → ℝ} (hf : IsNonnegDensity f) :
    IsProbabilityMeasure (densityMeasure f) := by
  constructor
  rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hae : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] f :=
    ae_restrict_of_forall_mem measurableSet_Ici (fun x hx ↦ hf.nonneg hx)
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrableOn hae, hf.integral_eq_one,
    ENNReal.ofReal_one]

/-- Cumulative distribution function on `ℝ` associated with a density `f` on `[0, ∞)` via
`ProbabilityTheory.cdf`. -/
noncomputable def densityCDF (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  cdf (densityMeasure f) x

theorem densityCDF_def (f : ℝ → ℝ) : densityCDF f = fun x ↦ cdf (densityMeasure f) x := by
  delta densityCDF; rfl

@[simp, grind =]
theorem densityCDF_apply (f : ℝ → ℝ) (x : ℝ) : densityCDF f x = cdf (densityMeasure f) x := by
  delta densityCDF; rfl

theorem densityCDF_nonneg (f : ℝ → ℝ) (x : ℝ) : 0 ≤ densityCDF f x := cdf_nonneg _ x
theorem densityCDF_le_one (f : ℝ → ℝ) (x : ℝ) : densityCDF f x ≤ 1 := cdf_le_one _ x
theorem monotone_densityCDF (f : ℝ → ℝ) : Monotone (densityCDF f) := monotone_cdf _

/-- For any `x : ℝ` and a probability density `f` on `[0, ∞)`, `densityCDF f x` equals the Lebesgue
integral of `f` over `[0, x]` (which is empty when `x < 0`). -/
theorem densityCDF_eq_integral_Icc {f : ℝ → ℝ} (hf : IsNonnegDensity f) (x : ℝ) :
    densityCDF f x = ∫ t in Icc 0 x, f t := by
  have hprob : IsProbabilityMeasure (densityMeasure f) := isProbabilityMeasure_densityMeasure hf
  rw [densityCDF_apply, @cdf_eq_real (densityMeasure f) hprob x, measureReal_def,
    densityMeasure_def, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ici]
  have hint : IntegrableOn f (Icc 0 x) := hf.integrableOn.mono_set Icc_subset_Ici_self
  have hae : 0 ≤ᵐ[volume.restrict (Icc 0 x)] f :=
    ae_restrict_of_forall_mem measurableSet_Icc (fun t ht ↦ hf.nonneg ht.1)
  have hnn : 0 ≤ ∫ t in Icc 0 x, f t :=
    setIntegral_nonneg measurableSet_Icc (fun t ht ↦ hf.nonneg ht.1)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hae, ENNReal.toReal_ofReal hnn]

/-- For any `x : ℝ` and a probability density `f` on `[0, ∞)`, `densityCDF f x` equals the Lebesgue
integral of `f` over `(0, x]`. -/
theorem densityCDF_eq_integral_Ioc {f : ℝ → ℝ} (hf : IsNonnegDensity f) (x : ℝ) :
    densityCDF f x = ∫ t in Ioc 0 x, f t := by
  rw [densityCDF_eq_integral_Icc hf x, integral_Icc_eq_integral_Ioc]

/-- For `x ≤ 0` and a probability density `f` on `[0, ∞)`, `densityCDF f x = 0`. -/
theorem densityCDF_of_nonpos {f : ℝ → ℝ} (hf : IsNonnegDensity f) {x : ℝ} (hx : x ≤ 0) :
    densityCDF f x = 0 := by
  have h0 : densityCDF f 0 = 0 := by
    rw [densityCDF_eq_integral_Ioc hf 0, Ioc_self, Measure.restrict_empty, integral_zero_measure]
  exact le_antisymm ((monotone_densityCDF f hx).trans_eq h0) (densityCDF_nonneg f x)

/-- Probability density `m * F(x)^{m - 1} * f(x)` of the maximum of `m` independent draws with
density `f` and cumulative distribution function `F`. -/
noncomputable def maxOrderDensity (f F : ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (m : ℝ) * (F x) ^ ((m : ℝ) - 1) * f x

theorem maxOrderDensity_def (f F : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    maxOrderDensity f F m x = (m : ℝ) * (F x) ^ ((m : ℝ) - 1) * f x := by
  delta maxOrderDensity; rfl

@[simp, grind =]
theorem maxOrderDensity_zero (f F : ℝ → ℝ) (x : ℝ) : maxOrderDensity f F 0 x = 0 := by
  simp [maxOrderDensity_def]

@[simp, grind =]
theorem maxOrderDensity_one (f F : ℝ → ℝ) (x : ℝ) : maxOrderDensity f F 1 x = f x := by
  simp [maxOrderDensity_def]

theorem maxOrderDensity_eq_pow (f F : ℝ → ℝ) {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    maxOrderDensity f F m x = (m : ℝ) * (F x) ^ (m - 1) * f x := by
  rw [maxOrderDensity_def, ← Nat.cast_one, ← Nat.cast_sub hm, Real.rpow_natCast]

theorem maxOrderDensity_nonneg {f F : ℝ → ℝ} {m : ℕ} {x : ℝ} (hf : 0 ≤ f x) (hF : 0 ≤ F x) :
    0 ≤ maxOrderDensity f F m x :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (Real.rpow_nonneg hF _)) hf

/-- When `F` is differentiable at `x` with derivative `f x` and `m ≥ 1`, `maxOrderDensity f F m x`
is the derivative of the maximum's cumulative distribution function `t ↦ (F t) ^ m` at `x`. -/
theorem hasDerivAt_cdf_pow_maxOrderDensity {f F : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hd : HasDerivAt F (f x) x) :
    HasDerivAt (fun t ↦ (F t) ^ m) (maxOrderDensity f F m x) x := by
  rw [maxOrderDensity_eq_pow f F hm x]; exact hd.pow m

/-- At every `x > 0` where a non-negative density `f` on `[0, ∞)` is continuous, `densityCDF f`
is differentiable with derivative `f x`. -/
theorem hasDerivAt_densityCDF_of_continuousAt {f : ℝ → ℝ} (hf : IsNonnegDensity f) {x : ℝ}
    (hx : 0 < x) (hcont : ContinuousAt f x) :
    HasDerivAt (densityCDF f) (f x) x := by
  have hev : (fun y ↦ ∫ t in (0 : ℝ)..y, f t) =ᶠ[𝓝 x] densityCDF f := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [densityCDF_eq_integral_Ioc hf y, intervalIntegral.integral_of_le hy.le]
  have hint : IntervalIntegrable f volume 0 x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr
      (hf.integrableOn.mono_set (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self))
  have hsm : StronglyMeasurableAtFilter f (𝓝 x) :=
    ⟨Ioi 0, Ioi_mem_nhds hx, (hf.integrableOn.mono_set Ioi_subset_Ici_self).aestronglyMeasurable⟩
  exact (intervalIntegral.integral_hasDerivAt_right hint hsm hcont).congr_of_eventuallyEq hev.symm

/-! ### Discrete and Continuous Sample-Maximum Objectives -/

/-- Single-sequence discrete objective `m * ∫_{x > 0} x * F(x)^{m - 1} * f(x) dx`. -/
noncomputable def singleH (f F : ℝ → ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) * ∫ x in Ioi (0 : ℝ), x * (F x) ^ ((m : ℝ) - 1) * f x

theorem singleH_def (f F : ℝ → ℝ) (m : ℕ) :
    singleH f F m = (m : ℝ) * ∫ x in Ioi (0 : ℝ), x * (F x) ^ ((m : ℝ) - 1) * f x := by
  delta singleH; rfl

@[simp, grind =]
theorem singleH_zero (f F : ℝ → ℝ) : singleH f F 0 = 0 := by
  simp [singleH_def]

@[simp, grind =]
theorem singleH_one (f F : ℝ → ℝ) :
    singleH f F 1 = ∫ x in Ioi (0 : ℝ), x * f x := by
  simp [singleH_def]

theorem singleH_eq_pow (f F : ℝ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    singleH f F m = (m : ℝ) * ∫ x in Ioi (0 : ℝ), x * (F x) ^ (m - 1) * f x := by
  rw [singleH_def]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ ?_)
  rw [← Nat.cast_one, ← Nat.cast_sub hm, Real.rpow_natCast]

theorem singleH_eq_integral_maxOrderDensity (f F : ℝ → ℝ) (m : ℕ) :
    singleH f F m = ∫ x in Ioi (0 : ℝ), x * maxOrderDensity f F m x := by
  rw [singleH_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ ?_)
  rw [maxOrderDensity_def]; ring

theorem singleH_nonneg {f F : ℝ → ℝ} (hf : ∀ x > 0, 0 ≤ f x) (hF : ∀ x > 0, 0 ≤ F x) (m : ℕ) :
    0 ≤ singleH f F m := by
  rw [singleH_def]
  refine mul_nonneg (Nat.cast_nonneg m) (setIntegral_nonneg measurableSet_Ioi (fun x hx ↦ ?_))
  exact mul_nonneg (mul_nonneg (le_of_lt hx) (Real.rpow_nonneg (hF x hx) _)) (hf x hx)

private theorem iIndepFun_extend_fin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {Z : Fin m → Ω → ℝ}
    (_hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun Z P) :
    iIndepFun (fun (j : ℕ) (ω : Ω) ↦ if h : j < m then Z ⟨j, h⟩ ω else 0) P := by
  let Y : ℕ → Ω → ℝ := fun j ω ↦ if h : j < m then Z ⟨j, h⟩ ω else 0
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hZ_indep ⊢
  intro S sets hsets
  let S₁ : Finset ℕ := S.filter (· < m)
  have hrest : ∀ j ∈ S \ S₁,
      (Y j ⁻¹' sets j = Set.univ ∧ P (Y j ⁻¹' sets j) = 1) ∨
      (Y j ⁻¹' sets j = ∅ ∧ P (Y j ⁻¹' sets j) = 0) := by
    intro j hj
    have hj_ge : ¬ j < m := by
      simp only [Finset.mem_sdiff, Finset.mem_filter, S₁] at hj
      exact fun hlt ↦ hj.2 ⟨hj.1, hlt⟩
    by_cases h0 : (0 : ℝ) ∈ sets j
    · left; have hu : Y j ⁻¹' sets j = Set.univ := by ext ω; simp [Y, hj_ge, h0]
      exact ⟨hu, by rw [hu, measure_univ]⟩
    · right; have he : Y j ⁻¹' sets j = ∅ := by ext ω; simp [Y, hj_ge, h0]
      exact ⟨he, by rw [he, measure_empty]⟩
  by_cases hzero : ∃ j ∈ S \ S₁, Y j ⁻¹' sets j = ∅
  · rcases hzero with ⟨j₀, hj₀, hemp⟩
    have hj₀S : j₀ ∈ S := (Finset.mem_sdiff.mp hj₀).1
    have hlhs : ⋂ j ∈ S, Y j ⁻¹' sets j = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hy ↦ by
        have := Set.mem_iInter₂.mp hy j₀ hj₀S; rw [hemp] at this; exact this
    rw [hlhs, measure_empty, ← Finset.mul_prod_erase S _ hj₀S, hemp, measure_empty, zero_mul]
  · push Not at hzero
    have hall_univ : ∀ j ∈ S \ S₁, Y j ⁻¹' sets j = Set.univ ∧ P (Y j ⁻¹' sets j) = 1 :=
      fun j hj ↦ (hrest j hj).resolve_right fun h ↦ (hzero j hj).ne_empty h.1
    have hinter_eq : (⋂ j ∈ S, Y j ⁻¹' sets j) = ⋂ j ∈ S₁, Y j ⁻¹' sets j := by
      ext ω; simp only [Set.mem_iInter]
      refine ⟨fun h j hj ↦ h j (Finset.mem_of_mem_filter _ hj), fun h j hj ↦ ?_⟩
      by_cases hlt : j < m
      · exact h j (Finset.mem_filter.mpr ⟨hj, hlt⟩)
      · rw [(hall_univ j (Finset.mem_sdiff.mpr ⟨hj, by simp [S₁, hlt]⟩)).1]; trivial
    have hprod_eq : (∏ j ∈ S, P (Y j ⁻¹' sets j)) = ∏ j ∈ S₁, P (Y j ⁻¹' sets j) := by
      rw [← Finset.prod_sdiff (Finset.filter_subset (· < m) S),
        Finset.prod_eq_one (fun j hj ↦ (hall_univ j hj).2), one_mul]
    rw [hinter_eq, hprod_eq]
    let T' : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) ∈ S)
    have hS_map : T'.image (fun i : Fin m ↦ (i : ℕ)) = S₁ := by
      ext j; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, T', S₁]
      exact ⟨by rintro ⟨i, hi, rfl⟩; exact ⟨hi, i.2⟩, fun ⟨hj, hlt⟩ ↦ ⟨⟨j, hlt⟩, hj, rfl⟩⟩
    rw [← hS_map, Finset.prod_image (fun i _ j _ hij ↦ Fin.ext hij)]
    have hYi : ∀ i : Fin m, Y (i : ℕ) = Z i := fun i ↦ by
      ext ω; simp only [Y, i.2, ↓reduceDIte]
    have hinter2 : (⋂ j ∈ T'.image (fun i : Fin m ↦ (i : ℕ)), Y j ⁻¹' sets j) =
        ⋂ i ∈ T', (Z i) ⁻¹' sets i := by
      ext ω; simp only [Set.mem_iInter, Finset.mem_image, forall_exists_index, and_imp]
      refine ⟨fun h i hi ↦ ?_, fun h j i hi hj ↦ ?_⟩
      · have h1 := h i i hi rfl; rwa [hYi] at h1
      · subst hj; rw [hYi]; exact h i hi
    have hprod2 : (∏ x ∈ T', P (Y x ⁻¹' sets x)) = ∏ x ∈ T', P (Z x ⁻¹' sets x) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [hYi]
    rw [hinter2, hprod2]
    refine hZ_indep T' (sets := fun i ↦ sets i) fun i hi ↦ hsets i ?_
    exact (Finset.mem_filter.mp hi).2

/-- Layer-cake identity for the maximum of `m ≥ 1` i.i.d. draws from `densityMeasure f`:
`singleH f (densityCDF f) m = ∫ t in Ioi (0 : ℝ), (1 - (densityCDF f t) ^ m)`. -/
theorem singleH_eq_integral_one_sub_cdf_pow {f : ℝ → ℝ} (hf : IsNonnegDensity f) {m : ℕ}
    (hm : 1 ≤ m) (hint : Integrable (fun x : ℝ ↦ max 0 x) (densityMeasure f)) :
    singleH f (densityCDF f) m = ∫ t in Ioi (0 : ℝ), (1 - (densityCDF f t) ^ m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  let μ : Measure ℝ := densityMeasure f
  let P_k : Measure (Fin (k + 1) → ℝ) := Measure.pi (fun _ ↦ μ)
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_densityMeasure hf
  have hPk_prob : IsProbabilityMeasure P_k := Measure.pi.instIsProbabilityMeasure _
  have hμ_ns : NullSingletonClass μ := ⟨fun x ↦ by
    dsimp only [μ]; rw [densityMeasure_def, withDensity_apply _ (measurableSet_singleton x)]
    simp⟩
  have hμ_nonpos : μ (Iic (0 : ℝ)) = 0 := by
    have h0 : μ.real (Iic (0 : ℝ)) = 0 := by
      rw [← @cdf_eq_real μ hμ_prob 0, ← densityCDF_apply, densityCDF_of_nonpos hf le_rfl]
    exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp h0
  let Z : Fin (k + 1) → (Fin (k + 1) → ℝ) → ℝ := fun i y ↦ max 0 (y i)
  let Y : ℕ → (Fin (k + 1) → ℝ) → ℝ := fun j y ↦ if h : j < k + 1 then Z ⟨j, h⟩ y else 0
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ measurable_const.max (measurable_pi_apply i)
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ by
    dsimp only [Y]; split_ifs with hj
    · exact hZ_meas ⟨j, hj⟩
    · exact measurable_const
  have hY_int : ∀ j, Integrable (Y j) P_k := fun j ↦ by
    dsimp only [Y]; split_ifs with hj
    · exact ((measurePreserving_eval (fun _ : Fin (k + 1) ↦ μ) ⟨j, hj⟩).integrable_comp
        (measurable_const.max measurable_id).aestronglyMeasurable).mpr hint
    · exact integrable_zero _ _ _
  have hY_indep : iIndepFun Y P_k :=
    iIndepFun_extend_fin hZ_meas <|
      iIndepFun_pi (μ := fun _ : Fin (k + 1) ↦ μ) (X := fun (_ : Fin (k + 1)) (x : ℝ) ↦ max 0 x)
        (fun _ ↦ (measurable_const.max measurable_id).aemeasurable)
  have hmapZ : ∀ i : Fin (k + 1), P_k.map (Z i) = μ.map (fun x : ℝ ↦ max 0 x) := fun i ↦ by
    have hcomp : Z i = (fun x : ℝ ↦ max 0 x) ∘ Function.eval i := rfl
    rw [hcomp,
      ← Measure.map_map (measurable_const.max measurable_id : Measurable fun x : ℝ ↦ max 0 x)
        (measurable_pi_apply i),
      (measurePreserving_eval (fun _ : Fin (k + 1) ↦ μ) i).map_eq]
  have hY_ident : ∀ j < k + 1, IdentDistrib (Y j) (Y 0) P_k P_k := fun j hj ↦
    ⟨(hY_meas j).aemeasurable, (hY_meas 0).aemeasurable, by
      have hYj : Y j = Z ⟨j, hj⟩ := by ext y; simp only [Y, hj, ↓reduceDIte]
      have hY0 : Y 0 = Z 0 := by ext y; simp only [Y, Nat.succ_pos, ↓reduceDIte]; rfl
      rw [hYj, hY0, hmapZ ⟨j, hj⟩, hmapZ 0]⟩
  have hlc := integral_finMax_eq_integral_one_sub_cdf_pow (Nat.succ_pos k)
    (fun j _ y ↦ by dsimp only [Y, Z]; split_ifs <;> simp)
    (fun j _ ↦ hY_meas j) (fun j _ ↦ hY_int j) hY_indep hY_ident
  have hcdf_eq : EqOn (fun t ↦ 1 - (cdf (P_k.map (Y 0)) t) ^ (k + 1))
      (fun t ↦ 1 - (densityCDF f t) ^ (k + 1)) (Ioi (0 : ℝ)) := by
    intro t ht
    have hY0 : Y 0 = Z 0 := by ext y; simp only [Y, Nat.succ_pos, ↓reduceDIte]; rfl
    have hprob0 : IsProbabilityMeasure (P_k.map (Y 0)) :=
      ⟨by rw [Measure.map_apply (hY_meas 0) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hc : cdf (P_k.map (Y 0)) t = densityCDF f t := by
      rw [@cdf_eq_real _ hprob0 t, densityCDF_apply, @cdf_eq_real μ hμ_prob t, hY0, hmapZ 0,
        measureReal_def, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic]
      congr 2; ext x; simp [ht.le]
    dsimp only; rw [hc]
  rw [← setIntegral_congr_fun measurableSet_Ioi hcdf_eq, ← hlc]
  have hae_pos : ∀ᵐ y ∂P_k, ∀ i : Fin (k + 1), 0 < y i := by
    rw [ae_all_iff]; intro i
    have h0 : P_k {y : Fin (k + 1) → ℝ | ¬ 0 < y i} = 0 := by
      have hpre : {y : Fin (k + 1) → ℝ | ¬ 0 < y i} = (fun y ↦ y i) ⁻¹' Iic 0 := by ext y; simp
      rw [hpre, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Iic,
        (measurePreserving_eval (fun _ : Fin (k + 1) ↦ μ) i).map_eq, hμ_nonpos]
    exact ae_iff.mpr (by simpa using h0)
  have hae_inj : ∀ᵐ y ∂P_k, Function.Injective y := by
    have hpair : ∀ i j : Fin (k + 1), i ≠ j → ∀ᵐ y ∂P_k, y i ≠ y j := fun i j hij ↦ by
      have h0 : P_k {y : Fin (k + 1) → ℝ | y i = y j} = 0 := by
        have hind : IndepFun (fun y : Fin (k + 1) → ℝ ↦ y i) (fun y ↦ y j) P_k :=
          (iIndepFun_pi (μ := fun _ : Fin (k + 1) ↦ μ) (X := fun _ (x : ℝ) ↦ x)
            fun _ ↦ aemeasurable_id).indepFun hij
        have hmap_pair : P_k.map (fun y : Fin (k + 1) → ℝ ↦ (y i, y j)) = μ.prod μ := by
          rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
              (measurable_pi_apply j).aemeasurable).mp hind,
            (measurePreserving_eval (fun _ : Fin (k + 1) ↦ μ) i).map_eq,
            (measurePreserving_eval (fun _ : Fin (k + 1) ↦ μ) j).map_eq]
        have hpre : (fun y : Fin (k + 1) → ℝ ↦ (y i, y j)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} =
            {y : Fin (k + 1) → ℝ | y i = y j} := rfl
        rw [← hpre, ← Measure.map_apply
          ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
          (measurableSet_eq_fun measurable_fst measurable_snd), hmap_pair,
          Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
        refine lintegral_eq_zero_iff' ?_ |>.mpr (Eventually.of_forall fun u ↦ ?_)
        · exact (measurable_measure_prodMk_left
            (measurableSet_eq_fun measurable_fst measurable_snd)).aemeasurable
        · have hsec : Prod.mk u ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {u} := by ext v; simp [eq_comm]
          simp [hsec, measure_singleton]
      exact ae_iff.mpr (by simpa [ne_eq] using h0)
    have hall : ∀ᵐ y ∂P_k, ∀ i j : Fin (k + 1), i ≠ j → y i ≠ y j := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
      rcases eq_or_ne i j with rfl | hij
      · exact Eventually.of_forall fun _ h ↦ False.elim (h rfl)
      · exact (hpair i j hij).mono fun y hy _ ↦ hy
    exact hall.mono fun y hy i j hij ↦ by_contra fun hne ↦ hy i j hne hij
  let indMax : Fin (k + 1) → (Fin (k + 1) → ℝ) → ℝ := fun i y ↦
    ({z : Fin (k + 1) → ℝ | 0 < z i ∧ ∀ j : Fin (k + 1), j ≠ i → z j < z i}).indicator
      (fun z ↦ z i) y
  have hae_sum : finMax Y (k + 1) =ᵐ[P_k] fun y ↦ ∑ i : Fin (k + 1), indMax i y := by
    filter_upwards [hae_pos, hae_inj] with y hpos hinj
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
    have hstrict : ∀ j : Fin (k + 1), j ≠ i₀ → y j < y i₀ := fun j hji ↦
      lt_of_le_of_ne (hi₀ j (Finset.mem_univ j)) fun heq ↦ hji (hinj heq)
    have hfinmax_eq : finMax Y (k + 1) y = y i₀ := by
      rw [finMax_def]
      refine le_antisymm
        (Finset.sup'_le (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k)) _ fun j hj ↦ ?_) ?_
      · have hjlt : j < k + 1 := Finset.mem_range.mp hj
        simp only [Y, Z, hjlt, ↓reduceDIte]
        exact max_le (hpos i₀).le (hi₀ ⟨j, hjlt⟩ (Finset.mem_univ _))
      · calc y i₀ = Y (i₀ : ℕ) y := by
              simp only [Y, Z, i₀.2, ↓reduceDIte, max_eq_right (hpos i₀).le]
          _ ≤ (Finset.range (k + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k))
                (fun j ↦ Y j y) :=
              Finset.le_sup' (fun j ↦ Y j y) (Finset.mem_range.mpr i₀.2)
    rw [hfinmax_eq, Finset.sum_eq_single i₀]
    · simp only [indMax, Set.indicator, Set.mem_ofPred_eq]; rw [ite_eq_left]
      exact ⟨hpos i₀, hstrict⟩
    · intro i _ hne
      have hnot : ¬ (0 < y i ∧ ∀ j : Fin (k + 1), j ≠ i → y j < y i) := fun h ↦
        lt_asymm (h.2 i₀ hne.symm) (hstrict i hne)
      simp only [indMax, Set.indicator, Set.mem_ofPred_eq]; rw [ite_eq_right]
      exact hnot
    · intro h; exact False.elim (h (Finset.mem_univ i₀))
  have hterm : ∀ i : Fin (k + 1),
      (∫ y, indMax i y ∂P_k) = ∫ x in Ioi (0 : ℝ), x * (densityCDF f x) ^ k * f x := fun i ↦ by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) i
    let μ' : Measure (Fin k → ℝ) := Measure.pi (fun _ ↦ μ)
    have hmp : MeasurePreserving e P_k (μ.prod μ') :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) i
    let g : ℝ × (Fin k → ℝ) → ℝ :=
      ({p : ℝ × (Fin k → ℝ) | 0 < p.1 ∧ ∀ r : Fin k, p.2 r < p.1}).indicator (fun p ↦ p.1)
    have hcomp : indMax i = g ∘ e := by
      ext y; simp only [indMax, g, Function.comp_apply, Set.indicator, Set.mem_ofPred_eq, e,
        MeasurableEquiv.piFinSuccAbove_apply]
      congr 1; apply propext
      refine ⟨fun ⟨hp, h⟩ ↦ ⟨hp, fun r ↦ h (i.succAbove r) (Fin.succAbove_ne i r)⟩,
        fun ⟨hp, h⟩ ↦ ⟨hp, fun j hji ↦ ?_⟩⟩
      obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hji; exact h r
    have hg_set : MeasurableSet {p : ℝ × (Fin k → ℝ) | 0 < p.1 ∧ ∀ r : Fin k, p.2 r < p.1} := by
      have heq : {p : ℝ × (Fin k → ℝ) | 0 < p.1 ∧ ∀ r : Fin k, p.2 r < p.1} =
          {p | 0 < p.1} ∩ ⋂ r : Fin k, {p | p.2 r < p.1} := by ext p; simp
      exact heq ▸ (measurableSet_lt measurable_const measurable_fst).inter
        (MeasurableSet.iInter fun r ↦
          measurableSet_lt ((measurable_pi_apply r).comp measurable_snd) measurable_fst)
    have hg_int : Integrable g (μ.prod μ') := by
      refine Integrable.mono' (hint.comp_fst (ν := μ'))
        (measurable_fst.indicator hg_set).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
      dsimp only [g, Set.indicator]; split_ifs with hp
      · rw [Real.norm_eq_abs, abs_of_pos hp.1]; exact le_max_right 0 p.1
      · simp
    have hmp_int : (∫ y, (g ∘ e) y ∂P_k) = ∫ p, g p ∂(μ.prod μ') := hmp.integral_comp' g
    rw [hcomp, hmp_int, integral_prod g hg_int]
    have hinner : ∀ u : ℝ, (∫ z, g (u, z) ∂μ') =
        if 0 < u then u * (densityCDF f u) ^ k else 0 := fun u ↦ by
      by_cases hu : 0 < u
      · have hset : {z : Fin k → ℝ | 0 < u ∧ ∀ r : Fin k, z r < u} =
            Set.univ.pi (fun _ : Fin k ↦ Iio u) := by ext z; simp [hu]
        have hg_u : (fun z ↦ g (u, z)) =
            ({z : Fin k → ℝ | 0 < u ∧ ∀ r : Fin k, z r < u}).indicator (fun _ ↦ u) := by
          ext z; simp [g, Set.indicator]
        have hIio : (μ (Iio u)).toReal = densityCDF f u := by
          have hdiff : Iic u \ {u} = Iio u := Set.Iic_sdiff_right
          rw [← hdiff, measure_sdiff_null (measure_singleton u), ← measureReal_def,
            ← @cdf_eq_real μ hμ_prob u, ← densityCDF_apply]
        rw [ite_eq_left_iff.mpr (fun hno ↦ False.elim (hno hu)), hg_u,
          integral_indicator (hset ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_Iio),
          setIntegral_const, smul_eq_mul, mul_comm, hset, measureReal_def, Measure.pi_pi,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow, hIio]
      · have hg0 : (fun z : Fin k → ℝ ↦ g (u, z)) = 0 := by ext z; simp [g, hu]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hu h)), hg0]; simp
    simp_rw [hinner]
    have hnonneg : 0 ≤ᵐ[μ] fun u : ℝ ↦ if 0 < u then u * (densityCDF f u) ^ k else 0 := by
      refine Eventually.of_forall fun u ↦ ?_; dsimp only; split_ifs with hu
      · exact mul_nonneg hu.le (pow_nonneg (densityCDF_nonneg f u) k)
      · exact le_rfl
    have haesm : AEStronglyMeasurable
        (fun u : ℝ ↦ if 0 < u then u * (densityCDF f u) ^ k else 0) μ :=
      (Measurable.ite measurableSet_Ioi
        (measurable_id.mul ((monotone_cdf μ).measurable.pow_const k))
        measurable_const).aestronglyMeasurable
    have haesm₀ : AEStronglyMeasurable
        (fun u : ℝ ↦ if 0 < u then u * (densityCDF f u) ^ k else 0) (volume.restrict (Ici 0)) :=
      (Measurable.ite measurableSet_Ioi
        (measurable_id.mul ((monotone_cdf μ).measurable.pow_const k))
        measurable_const).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae hnonneg haesm]
    dsimp only [μ]; rw [densityMeasure_def]
    rw [lintegral_withDensity_eq_lintegral_mul₀ (hf.integrableOn.aemeasurable.ennreal_ofReal)
      haesm₀.aemeasurable.ennreal_ofReal]
    have hnonneg_vol : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun u : ℝ ↦ u * (densityCDF f u) ^ k * f u :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        mul_nonneg (mul_nonneg hu.le (pow_nonneg (densityCDF_nonneg f u) k)) (hf.nonneg hu.le)
    have haesm_vol : AEStronglyMeasurable (fun u : ℝ ↦ u * (densityCDF f u) ^ k * f u)
        (volume.restrict (Ioi (0 : ℝ))) :=
      ((measurable_id.mul ((monotone_cdf μ).measurable.pow_const k)).aestronglyMeasurable.mul
        (hf.integrableOn.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono Set.Ioi_subset_Ici_self le_rfl)))
    rw [integral_eq_lintegral_of_nonneg_ae hnonneg_vol haesm_vol,
      Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    congr 1
    refine lintegral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
    have hu_pos : 0 < u := hu
    simp only [Pi.mul_apply, hu_pos, ↓reduceIte, ← ENNReal.ofReal_mul (hf.nonneg hu_pos.le)]
    congr 1; ring
  have hint_ind : ∀ i : Fin (k + 1), Integrable (indMax i) P_k := fun i ↦ by
    have hset_i : MeasurableSet
        {z : Fin (k + 1) → ℝ | 0 < z i ∧ ∀ j : Fin (k + 1), j ≠ i → z j < z i} := by
      have heq : {z : Fin (k + 1) → ℝ | 0 < z i ∧ ∀ j : Fin (k + 1), j ≠ i → z j < z i} =
          {z | 0 < z i} ∩ ⋂ j : Fin (k + 1), ⋂ (_ : j ≠ i), {z | z j < z i} := by ext z; simp
      exact heq ▸ (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
        (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
          measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))
    refine Integrable.mono' (hY_int i)
      ((measurable_pi_apply i).indicator hset_i).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    dsimp only [indMax, Y, Z, Set.indicator]; split_ifs with hset hlt
    · rw [Real.norm_eq_abs, abs_of_pos hset.1]; exact le_max_right 0 _
    · exact False.elim (hlt i.2)
    · simp only [norm_zero]; exact le_max_of_le_left le_rfl
    · simp
  have hsum_int : (∫ y, ∑ i : Fin (k + 1), indMax i y ∂P_k) =
      ∑ i : Fin (k + 1), ∫ y, indMax i y ∂P_k := by
    have hgen : ∀ s : Finset (Fin (k + 1)),
        (∫ y, ∑ i ∈ s, indMax i y ∂P_k) = ∑ i ∈ s, ∫ y, indMax i y ∂P_k := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hs_int : Integrable (fun y ↦ ∑ i ∈ s, indMax i y) P_k := by
          clear ha ih; induction s using Finset.induction_on with
          | empty => exact integrable_zero _ _ _
          | @insert b t hb iht =>
            simp_rw [Finset.sum_insert hb]; exact (hint_ind b).add iht
        simp_rw [Finset.sum_insert ha]; rw [integral_add (hint_ind a) hs_int, ih]
    exact hgen Finset.univ
  rw [integral_congr_ae hae_sum, hsum_int]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [singleH_eq_pow f (densityCDF f) (Nat.succ_pos k)]; simp

/-- Equivalence between `seqMaxReward` and the density integral `singleH`: when sequence `i` has
marginal law `densityMeasure (f i)` with `IsNonnegDensity (f i)`, `seqMaxReward X P i m` equals
`singleH (f i) (densityCDF (f i)) m` for all `m ≤ n`. -/
theorem seqMaxReward_eq_singleH {Ω : Type*} [MeasurableSpace Ω] {M n : ℕ}
    {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω} (hModel : IsMultiSeqModel X P)
    {f : ℝ → ℝ} (hf : IsNonnegDensity f) {i : Fin M} {j₀ : Fin n}
    (hmap : P.map (X i j₀) = densityMeasure f) {m : ℕ} (hmn : m ≤ n) :
    seqMaxReward X P i m = singleH f (densityCDF f) m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hn0 : 0 < n := lt_of_lt_of_le hm hmn
    let _ : IsProbabilityMeasure P := hModel.isProbabilityMeasure
    let Z : Fin m → Ω → ℝ := fun r ω ↦ X i ⟨r.1, lt_of_lt_of_le r.2 hmn⟩ ω
    let Y : ℕ → Ω → ℝ := fun j ω ↦ if h : j < m then Z ⟨j, h⟩ ω else 0
    have hZ_meas : ∀ r, Measurable (Z r) := fun r ↦ hModel.measurable i _
    have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ by
      dsimp only [Y]; split_ifs with hj
      · exact hZ_meas ⟨j, hj⟩
      · exact measurable_const
    have hY_int : ∀ j, Integrable (Y j) P := fun j ↦ by
      dsimp only [Y]; split_ifs with hj
      · exact hModel.integrable i _
      · exact integrable_zero _ _ _
    have hY_indep : iIndepFun Y P :=
      iIndepFun_extend_fin hZ_meas <|
        iIndepFun.precomp (f := fun j ↦ X i j)
          (g := fun r : Fin m ↦ (⟨r.1, lt_of_lt_of_le r.2 hmn⟩ : Fin n))
          (fun _ _ hrs ↦ Fin.ext (Fin.mk.inj hrs)) (hModel.iIndepFun_seq i)
    have hY_ident : ∀ j < m, IdentDistrib (Y j) (Y 0) P P := fun j hj ↦ by
      have hYj : Y j = X i ⟨j, lt_of_lt_of_le hj hmn⟩ := by ext ω; simp only [Y, Z, hj, ↓reduceDIte]
      have hY0 : Y 0 = X i ⟨0, hn0⟩ := by ext ω; simp only [Y, Z, hm, ↓reduceDIte]
      rw [hYj, hY0]; exact hModel.identDistrib i ⟨j, lt_of_lt_of_le hj hmn⟩ ⟨0, hn0⟩
    have hseq_eq : seqMaxReward X P i m = ∫ ω, finMax Y m ω ∂P := by
      rw [seqMaxReward_def]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      rw [seqPrefixMax_eq_sup' X i hm hn0 ω, finMax_def]
      let fIdx : {j // j ∈ Finset.range m} → Fin n :=
        fun j ↦ ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) hmn⟩
      have hset_eq : (Finset.univ.filter (fun j : Fin n ↦ j.1 < m)) =
          (Finset.range m).attach.image fIdx := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, fIdx]
        exact ⟨fun hjm ↦ ⟨⟨j.1, Finset.mem_range.mpr hjm⟩, Fin.ext rfl⟩,
          by rintro ⟨k, rfl⟩; exact Finset.mem_range.mp k.2⟩
      have hne0 : (Finset.univ.filter (fun j : Fin n ↦ j.1 < m)).Nonempty :=
        ⟨⟨0, hn0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
      have hne_att : (Finset.range m).attach.Nonempty :=
        (Finset.nonempty_range_iff.mpr hm.ne').attach
      have heq1 : (Finset.univ.filter (fun j : Fin n ↦ j.1 < m)).sup' hne0 (fun j ↦ X i j ω) =
          ((Finset.range m).attach.image fIdx).sup' (hne_att.image fIdx) (fun j ↦ X i j ω) :=
        Finset.sup'_congr hne0 hset_eq fun _ _ ↦ rfl
      rw [heq1, Finset.sup'_image, dite_eq_left hm]
      refine le_antisymm
        (Finset.sup'_le hne_att _ fun j _ ↦ ?_)
        (Finset.sup'_le (Finset.nonempty_range_iff.mpr hm.ne') _ fun r hr ↦ ?_)
      · have hjm : j.1 < m := Finset.mem_range.mp j.2
        have heqY : X i (fIdx j) ω = Y j.1 ω := by
          simp only [Y, Z, fIdx, hjm, ↓reduceDIte]
        dsimp only [Function.comp_apply]
        rw [heqY]
        exact Finset.le_sup' (fun r ↦ Y r ω) j.2
      · have hrm : r < m := Finset.mem_range.mp hr
        have heqY : Y r ω = X i (fIdx ⟨r, hr⟩) ω := by
          simp only [Y, Z, fIdx, hrm, ↓reduceDIte]
        rw [heqY]
        exact Finset.le_sup' ((fun j ↦ X i j ω) ∘ fIdx) (Finset.mem_attach _ ⟨r, hr⟩)
    have hY0_map : P.map (Y 0) = densityMeasure f := by
      have hY0 : Y 0 = X i ⟨0, hn0⟩ := by ext ω; simp only [Y, Z, hm, ↓reduceDIte]
      rw [hY0, (hModel.identDistrib i ⟨0, hn0⟩ j₀).map_eq, hmap]
    have hint_max : Integrable (fun x : ℝ ↦ max 0 x) (densityMeasure f) := by
      rw [← hmap, integrable_map_measure (by fun_prop) (hModel.measurable i j₀).aemeasurable]
      exact (integrable_const 0).sup (hModel.integrable i j₀)
    rw [hseq_eq, integral_finMax_eq_integral_one_sub_cdf_pow hm
        (fun j _ ω ↦ by
          dsimp only [Y, Z]
          by_cases hj : j < m
          · simp only [hj, ↓reduceDIte]
            exact hModel.nonneg i _ ω
          · simp only [hj, ↓reduceDIte, le_rfl])
        (fun j _ ↦ hY_meas j) (fun j _ ↦ hY_int j) hY_indep hY_ident,
      hY0_map, singleH_eq_integral_one_sub_cdf_pow hf hm hint_max]
    simp_rw [densityCDF_apply]

/-- Single-sequence continuous relaxation objective
`(c * n) * ∫_{x > 0} x * F(x)^{c * n - 1} * f(x) dx`. -/
noncomputable def singleG (f F : ℝ → ℝ) (n : ℕ) (c : ℝ) : ℝ :=
  (c * (n : ℝ)) * ∫ x in Ioi (0 : ℝ), x * (F x) ^ (c * (n : ℝ) - 1) * f x

theorem singleG_def (f F : ℝ → ℝ) (n : ℕ) (c : ℝ) :
    singleG f F n c =
      (c * (n : ℝ)) * ∫ x in Ioi (0 : ℝ), x * (F x) ^ (c * (n : ℝ) - 1) * f x := by
  delta singleG; rfl

@[simp, grind =]
theorem singleG_zero_right (f F : ℝ → ℝ) (n : ℕ) : singleG f F n 0 = 0 := by
  simp [singleG_def]

@[simp, grind =]
theorem singleG_zero_left (f F : ℝ → ℝ) (c : ℝ) : singleG f F 0 c = 0 := by
  simp [singleG_def]

theorem singleG_div_eq_singleH (f F : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    singleG f F n ((m : ℝ) / (n : ℝ)) = singleH f F m := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [singleG_def, singleH_def, div_mul_cancel₀ _ hn0]

theorem singleG_nonneg {f F : ℝ → ℝ} (hf : ∀ x > 0, 0 ≤ f x) (hF : ∀ x > 0, 0 ≤ F x)
    (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ singleG f F n c := by
  rw [singleG_def]
  refine mul_nonneg (mul_nonneg hc (Nat.cast_nonneg n))
    (setIntegral_nonneg measurableSet_Ioi (fun x hx ↦ ?_))
  exact mul_nonneg (mul_nonneg (le_of_lt hx) (Real.rpow_nonneg (hF x hx) _)) (hf x hx)

/-- Discrete multi-sequence objective `H(n_1, ..., n_M)` summing `singleH` across all `M`
sequences. -/
noncomputable def objH {M : ℕ} (f F : Fin M → ℝ → ℝ) (m : Fin M → ℕ) : ℝ :=
  ∑ i, singleH (f i) (F i) (m i)

theorem objH_def {M : ℕ} (f F : Fin M → ℝ → ℝ) (m : Fin M → ℕ) :
    objH f F m =
      ∑ i, (m i : ℝ) * ∫ x in Ioi (0 : ℝ), x * (F i x) ^ ((m i : ℝ) - 1) * f i x := by
  delta objH singleH; rfl

theorem objH_eq_sum_singleH {M : ℕ} (f F : Fin M → ℝ → ℝ) (m : Fin M → ℕ) :
    objH f F m = ∑ i, singleH (f i) (F i) (m i) := by delta objH; rfl

/-- Equivalence between `∑ i, seqMaxReward X P i (c i)` and `objH` across all `M` sequences:
for every `c ∈ BudgetSet M n K`,
`∑ i, seqMaxReward X P i (c i) = objH f (fun i ↦ densityCDF (f i)) c`. -/
theorem sum_seqMaxReward_eq_objH {Ω : Type*} [MeasurableSpace Ω] {M n K : ℕ}
    {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω} (hModel : IsMultiSeqModel X P)
    {f : Fin M → ℝ → ℝ} (hf : ∀ i, IsNonnegDensity (f i)) {j₀ : Fin n}
    (hmap : ∀ i, P.map (X i j₀) = densityMeasure (f i))
    {c : Fin M → ℕ} (hc : c ∈ BudgetSet M n K) :
    (∑ i : Fin M, seqMaxReward X P i (c i)) = objH f (fun i ↦ densityCDF (f i)) c := by
  rw [objH_eq_sum_singleH]
  exact Finset.sum_congr rfl fun i _ ↦ seqMaxReward_eq_singleH hModel (hf i) (hmap i) (hc.1 i).2

@[simp, grind =]
theorem objH_zero {M : ℕ} (f F : Fin M → ℝ → ℝ) : objH f F 0 = 0 := by
  simp [objH_eq_sum_singleH]

/-- Continuous multi-sequence relaxation objective `G(c_1, ..., c_M)` on
`EuclideanSpace ℝ (Fin M)`. -/
noncomputable def objG {M : ℕ} (f F : Fin M → ℝ → ℝ) (n : ℕ)
    (c : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ∑ i, singleG (f i) (F i) n (c i)

theorem objG_def {M : ℕ} (f F : Fin M → ℝ → ℝ) (n : ℕ) (c : EuclideanSpace ℝ (Fin M)) :
    objG f F n c =
      ∑ i, (c i * (n : ℝ)) *
        ∫ x in Ioi (0 : ℝ), x * (F i x) ^ (c i * (n : ℝ) - 1) * f i x := by
  delta objG singleG; rfl

theorem objG_eq_sum_singleG {M : ℕ} (f F : Fin M → ℝ → ℝ) (n : ℕ)
    (c : EuclideanSpace ℝ (Fin M)) :
    objG f F n c = ∑ i, singleG (f i) (F i) n (c i) := by delta objG; rfl

@[simp, grind =]
theorem objG_zero {M : ℕ} (f F : Fin M → ℝ → ℝ) (n : ℕ) :
    objG f F n 0 = 0 := by simp [objG_eq_sum_singleG]

/-- Normalized sample-rate vector `c_i = m_i / n` in `EuclideanSpace ℝ (Fin M)` associated with an
integer sample-count vector `m : Fin M → ℕ`. -/
noncomputable def scaleVec {M : ℕ} (n : ℕ) (m : Fin M → ℕ) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 (fun i ↦ (m i : ℝ) / (n : ℝ))

theorem scaleVec_def {M : ℕ} (n : ℕ) (m : Fin M → ℕ) :
    scaleVec n m = WithLp.toLp 2 (fun i ↦ (m i : ℝ) / (n : ℝ)) := by delta scaleVec; rfl

@[simp, grind =]
theorem scaleVec_apply {M : ℕ} (n : ℕ) (m : Fin M → ℕ) (i : Fin M) :
    scaleVec n m i = (m i : ℝ) / (n : ℝ) := by delta scaleVec; rfl

/-- Exact agreement between the continuous relaxation objective `G` at `(m_1 / n, ..., m_M / n)`
and the discrete objective `H(m_1, ..., m_M)` when `n ≥ 1`. -/
theorem objG_scaleVec_eq_objH {M : ℕ} (f F : Fin M → ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (m : Fin M → ℕ) :
    objG f F n (scaleVec n m) = objH f F m := by
  rw [objG_eq_sum_singleG, objH_eq_sum_singleH]
  exact Finset.sum_congr rfl fun i _ ↦ singleG_div_eq_singleH (f i) (F i) hn (m i)

theorem objG_div_eq_objH {M : ℕ} (f F : Fin M → ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) (m : Fin M → ℕ) :
    objG f F n (WithLp.toLp 2 (fun i ↦ (m i : ℝ) / (n : ℝ))) = objH f F m :=
  objG_scaleVec_eq_objH f F hn m

/-! ### Feasible Domains for Exact, Relaxed, and Rounded Allocation Problems -/

/-- Continuous relaxation domain `{c ∈ [0, 1]^M | ∑ i, c_i = K}` in `EuclideanSpace ℝ (Fin M)`. -/
def domainD (M : ℕ) (K : ℝ) : Set (EuclideanSpace ℝ (Fin M)) :=
  {c | (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ ∑ i, c i = K}

theorem domainD_def (M : ℕ) (K : ℝ) :
    domainD M K = {c | (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ ∑ i, c i = K} := by delta domainD; rfl

@[simp, grind =]
theorem mem_domainD_iff {M : ℕ} {K : ℝ} {c : EuclideanSpace ℝ (Fin M)} :
    c ∈ domainD M K ↔ (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ ∑ i, c i = K := domainD_def M K ▸ Iff.rfl

theorem isClosed_domainD (M : ℕ) (K : ℝ) : IsClosed (domainD M K) := by
  have hcoord : ∀ i : Fin M, Continuous (fun c : EuclideanSpace ℝ (Fin M) ↦ c i) :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have h1 : IsClosed {c : EuclideanSpace ℝ (Fin M) | ∀ i, 0 ≤ c i ∧ c i ≤ 1} := by
    have heq : {c : EuclideanSpace ℝ (Fin M) | ∀ i, 0 ≤ c i ∧ c i ≤ 1} =
        ⋂ i : Fin M, ({c | 0 ≤ c i} ∩ {c | c i ≤ 1}) := by ext c; simp
    exact heq ▸ isClosed_iInter fun i ↦
      (isClosed_le continuous_const (hcoord i)).inter (isClosed_le (hcoord i) continuous_const)
  let sumCLM : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ := ∑ i : Fin M, EuclideanSpace.proj (𝕜 := ℝ) i
  have hsum_eq : (fun c : EuclideanSpace ℝ (Fin M) ↦ ∑ i, c i) = sumCLM := by ext c; simp [sumCLM]
  exact h1.inter (hsum_eq ▸ isClosed_eq sumCLM.continuous continuous_const)

theorem norm_le_sqrt_of_mem_domainD {M : ℕ} {K : ℝ} {c : EuclideanSpace ℝ (Fin M)}
    (hc : c ∈ domainD M K) :
    ‖c‖ ≤ √(M : ℝ) := by
  rw [← sq_le_sq₀ (norm_nonneg c) (Real.sqrt_nonneg M), EuclideanSpace.real_norm_sq_eq,
    Real.sq_sqrt (Nat.cast_nonneg M)]
  calc
    ∑ i : Fin M, (c i) ^ 2 ≤ ∑ _ : Fin M, (1 : ℝ) := by
      refine Finset.sum_le_sum (fun i _ ↦ ?_)
      have h0 := (hc.1 i).1
      have h1 := (hc.1 i).2
      nlinarith
    _ = (M : ℝ) := by simp

theorem isBounded_domainD (M : ℕ) (K : ℝ) : Bornology.IsBounded (domainD M K) :=
  isBounded_iff_forall_norm_le.mpr ⟨√(M : ℝ), fun _ hc ↦ norm_le_sqrt_of_mem_domainD hc⟩

theorem isCompact_domainD (M : ℕ) (K : ℝ) : IsCompact (domainD M K) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_domainD M K) (isBounded_domainD M K)

theorem convex_domainD (M : ℕ) (K : ℝ) : Convex ℝ (domainD M K) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i).1) (mul_nonneg hb (hy.1 i).1)
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      a * x i + b * y i ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.1 i).2 ha)
          (mul_le_mul_of_nonneg_left (hy.1 i).2 hb)
      _ = 1 := by linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    rw [hx.2, hy.2, ← add_mul, hab, one_mul]

@[simp]
theorem domainD_nonempty_iff (M : ℕ) (K : ℝ) :
    (domainD M K).Nonempty ↔ 0 ≤ K ∧ K ≤ (M : ℝ) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨?_, ?_⟩
    · rw [← hc.2]
      exact Finset.sum_nonneg (fun i _ ↦ (hc.1 i).1)
    · rw [← hc.2]
      calc
        ∑ i : Fin M, c i ≤ ∑ _ : Fin M, (1 : ℝ) := Finset.sum_le_sum (fun i _ ↦ (hc.1 i).2)
        _ = (M : ℝ) := by simp
  · rintro ⟨hK0, hKM⟩
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · simp only [Nat.cast_zero] at hKM
      have hKeq : K = 0 := le_antisymm hKM hK0
      subst hKeq
      exact ⟨0, fun i ↦ Fin.elim0 i, by simp⟩
    · have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
      refine ⟨WithLp.toLp 2 (fun _ : Fin M ↦ K / (M : ℝ)), fun _ ↦ ⟨?_, ?_⟩, ?_⟩
      · exact div_nonneg hK0 hMposR.le
      · exact (div_le_one hMposR).mpr hKM
      · simp [mul_div_cancel₀ _ hMposR.ne']

/-- Feasible set `{m : Fin M → ℕ | (∀ i, m i ≤ n) ∧ ∑ i, m i = K * n}` of the exact integer
allocation problem. -/
def feasibleP1 (M n K : ℕ) : Set (Fin M → ℕ) :=
  {m | (∀ i, m i ≤ n) ∧ ∑ i, m i = K * n}

theorem feasibleP1_def (M n K : ℕ) :
    feasibleP1 M n K = {m | (∀ i, m i ≤ n) ∧ ∑ i, m i = K * n} := by
  delta feasibleP1; rfl

@[simp, grind =]
theorem mem_feasibleP1_iff {M n K : ℕ} {m : Fin M → ℕ} :
    m ∈ feasibleP1 M n K ↔ (∀ i, m i ≤ n) ∧ ∑ i, m i = K * n :=
  feasibleP1_def M n K ▸ Iff.rfl

/-- Every strictly positive observation budget `m ∈ BudgetSet M n K` belongs to `feasibleP1 M n K`.
-/
theorem budgetSet_subset_feasibleP1 (M n K : ℕ) :
    BudgetSet M n K ⊆ feasibleP1 M n K :=
  fun _ hm ↦ ⟨fun i ↦ (hm.1 i).2, hm.2⟩

theorem feasibleP1_finite (M n K : ℕ) : (feasibleP1 M n K).Finite :=
  (Set.Finite.pi (fun _ : Fin M ↦ Set.finite_Iic n)).subset fun _ hm i _ ↦ hm.1 i

/-- The exhaustive search space of the exact integer problem has size at most `(n + 1) ^ M`. -/
theorem card_feasibleP1_le (M n K : ℕ) :
    (feasibleP1_finite M n K).toFinset.card ≤ (n + 1) ^ M := by
  have hsub : (feasibleP1_finite M n K).toFinset ⊆
      Fintype.piFinset (fun _ : Fin M ↦ Finset.range (n + 1)) := by
    intro m hm
    rw [Set.Finite.mem_toFinset, mem_feasibleP1_iff] at hm
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hm.1 i))
  calc
    (feasibleP1_finite M n K).toFinset.card
      ≤ (Fintype.piFinset (fun _ : Fin M ↦ Finset.range (n + 1))).card :=
        Finset.card_le_card hsub
    _ = (n + 1) ^ M := by simp [Fintype.card_piFinset]

@[simp]
theorem feasibleP1_nonempty_iff (M n K : ℕ) :
    (feasibleP1 M n K).Nonempty ↔ K * n ≤ M * n := by
  constructor
  · rintro ⟨m, hm⟩
    rw [← hm.2]
    calc
      ∑ i : Fin M, m i ≤ ∑ _ : Fin M, n := Finset.sum_le_sum (fun i _ ↦ hm.1 i)
      _ = M * n := by simp
  · intro hKn
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · exact ⟨0, fun _ ↦ le_rfl, by simp⟩
    · have hKM : K ≤ M := Nat.le_of_mul_le_mul_right hKn hnpos
      refine ⟨fun i : Fin M ↦ if (i : ℕ) < K then n else 0, fun i ↦ ?_, ?_⟩
      · dsimp only
        split_ifs <;> omega
      · have hcard : (Finset.univ.filter (fun i : Fin M ↦ (i : ℕ) < K)).card = K := by
          let e : Fin K ↪ Fin M := Fin.castLEEmb hKM
          have heq : Finset.univ.filter (fun i : Fin M ↦ (i : ℕ) < K) =
              Finset.univ.map e := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
            constructor
            · intro hi
              exact ⟨⟨i, hi⟩, rfl⟩
            · rintro ⟨j, rfl⟩
              exact j.isLt
          rw [heq, Finset.card_map, Finset.card_fin]
        rw [← Finset.sum_filter, Finset.sum_const, hcard, smul_eq_mul]

theorem feasibleP1_nonempty_of_le {M n K : ℕ} (hKM : K ≤ M) :
    (feasibleP1 M n K).Nonempty :=
  (feasibleP1_nonempty_iff M n K).mpr (Nat.mul_le_mul_right n hKM)

theorem scaleVec_mem_domainD {M n K : ℕ} (hn : 1 ≤ n) {m : Fin M → ℕ}
    (hm : m ∈ feasibleP1 M n K) :
    scaleVec n m ∈ domainD M (K : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_⟩
  · exact div_nonneg (Nat.cast_nonneg (m i)) hnpos.le
  · exact (div_le_one hnpos).mpr (Nat.cast_le.mpr (hm.1 i))
  · simp only [scaleVec_apply, ← Finset.sum_div]
    have hsum : (∑ i : Fin M, (m i : ℝ)) = ((K * n : ℕ) : ℝ) := by
      exact_mod_cast hm.2
    rw [hsum, Nat.cast_mul, mul_div_cancel_right₀ _ hnpos.ne']

/-- Feasible set of the localized integer rounding problem: integer sample counts `m` satisfying
`⌊cHat_i * n⌋ ≤ m_i ≤ ⌈cHat_i * n⌉` for all `i` and `∑ i, m_i = K * n`. -/
def feasibleP3 (M n K : ℕ) (cHat : EuclideanSpace ℝ (Fin M)) : Set (Fin M → ℕ) :=
  {m | (∀ i, ⌊cHat i * (n : ℝ)⌋ ≤ (m i : ℤ) ∧ (m i : ℤ) ≤ ⌈cHat i * (n : ℝ)⌉) ∧
    ∑ i, m i = K * n}

theorem feasibleP3_def (M n K : ℕ) (cHat : EuclideanSpace ℝ (Fin M)) :
    feasibleP3 M n K cHat =
      {m | (∀ i, ⌊cHat i * (n : ℝ)⌋ ≤ (m i : ℤ) ∧ (m i : ℤ) ≤ ⌈cHat i * (n : ℝ)⌉) ∧
        ∑ i, m i = K * n} := by
  delta feasibleP3; rfl

@[simp, grind =]
theorem mem_feasibleP3_iff {M n K : ℕ} {cHat : EuclideanSpace ℝ (Fin M)} {m : Fin M → ℕ} :
    m ∈ feasibleP3 M n K cHat ↔
      (∀ i, ⌊cHat i * (n : ℝ)⌋ ≤ (m i : ℤ) ∧ (m i : ℤ) ≤ ⌈cHat i * (n : ℝ)⌉) ∧
        ∑ i, m i = K * n :=
  feasibleP3_def M n K cHat ▸ Iff.rfl

/-- Whenever `cHat ∈ domainD M K`, every rounded allocation in `feasibleP3 M n K cHat` automatically
satisfies `m i ≤ n` and hence belongs to `feasibleP1 M n K`. -/
theorem feasibleP3_subset_feasibleP1 {M n K : ℕ} {cHat : EuclideanSpace ℝ (Fin M)}
    (hc : cHat ∈ domainD M (K : ℝ)) :
    feasibleP3 M n K cHat ⊆ feasibleP1 M n K := by
  intro m hm
  refine ⟨fun i ↦ ?_, hm.2⟩
  have hceil : ⌈cHat i * (n : ℝ)⌉ ≤ (n : ℤ) := Int.ceil_le.mpr <|
    (mul_le_mul_of_nonneg_right (hc.1 i).2 (Nat.cast_nonneg n)).trans_eq (by simp)
  exact Int.ofNat_le.mp ((hm.1 i).2.trans hceil)

theorem mem_feasibleP3_iff_of_mem_domainD {M n K : ℕ} {cHat : EuclideanSpace ℝ (Fin M)}
    (hc : cHat ∈ domainD M (K : ℝ)) {m : Fin M → ℕ} :
    m ∈ feasibleP3 M n K cHat ↔
      (∀ i, ⌊cHat i * (n : ℝ)⌋ ≤ (m i : ℤ) ∧ (m i : ℤ) ≤ ⌈cHat i * (n : ℝ)⌉) ∧
        m ∈ feasibleP1 M n K :=
  ⟨fun hm ↦ ⟨hm.1, feasibleP3_subset_feasibleP1 hc hm⟩, fun hm ↦ ⟨hm.1, hm.2.2⟩⟩

theorem feasibleP3_finite (M n K : ℕ) (cHat : EuclideanSpace ℝ (Fin M)) :
    (feasibleP3 M n K cHat).Finite :=
  (Set.Finite.pi (fun _ : Fin M ↦ Set.finite_Iic (K * n))).subset fun _ hm i _ ↦
    hm.2 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- For `cHat ∈ domainD M K`, the rounded search space `feasibleP3 M n K cHat` has cardinality at
most `2 ^ M`, independent of `n`. -/
theorem card_feasibleP3_le {M n K : ℕ} {cHat : EuclideanSpace ℝ (Fin M)}
    (hc : cHat ∈ domainD M (K : ℝ)) :
    (feasibleP3_finite M n K cHat).toFinset.card ≤ 2 ^ M := by
  classical
  let box : Fin M → Finset ℕ := fun i ↦
    {Int.toNat ⌊cHat i * (n : ℝ)⌋, Int.toNat ⌈cHat i * (n : ℝ)⌉}
  have hsub : (feasibleP3_finite M n K cHat).toFinset ⊆ Fintype.piFinset box := by
    intro m hm
    rw [Set.Finite.mem_toFinset, mem_feasibleP3_iff] at hm
    rw [Fintype.mem_piFinset]; intro i
    have hx0 : 0 ≤ cHat i * (n : ℝ) := mul_nonneg (hc.1 i).1 (Nat.cast_nonneg n)
    have hf0 : 0 ≤ ⌊cHat i * (n : ℝ)⌋ := Int.floor_nonneg.mpr hx0
    have hc0 : 0 ≤ ⌈cHat i * (n : ℝ)⌉ := hf0.trans (Int.floor_le_ceil _)
    have hgap : ⌈cHat i * (n : ℝ)⌉ ≤ ⌊cHat i * (n : ℝ)⌋ + 1 := Int.ceil_le_floor_add_one _
    have hmi := hm.1 i
    simp only [box, Finset.mem_insert, Finset.mem_singleton]; omega
  calc
    (feasibleP3_finite M n K cHat).toFinset.card
      ≤ (Fintype.piFinset box).card := Finset.card_le_card hsub
    _ = ∏ i : Fin M, (box i).card := Fintype.card_piFinset box
    _ ≤ ∏ _ : Fin M, 2 := Finset.prod_le_prod (fun _ _ ↦ Finset.card_le_two)
    _ = 2 ^ M := by simp

private theorem exists_nat_between_of_sum_eq {M : ℕ} :
    ∀ (d : ℕ) (a b : Fin M → ℕ) (S : ℕ),
      (∀ i, a i ≤ b i) → ∑ i, a i + d = S → S ≤ ∑ i, b i →
      ∃ m : Fin M → ℕ, (∀ i, a i ≤ m i ∧ m i ≤ b i) ∧ ∑ i, m i = S
  | 0, a, _, S, hab, hd, _ => ⟨a, fun i ↦ ⟨le_rfl, hab i⟩, by omega⟩
  | d + 1, a, b, S, hab, hd, hSb => by
      classical
      have hlt : ∑ i, a i < ∑ i, b i := by omega
      have hex : ∃ i ∈ Finset.univ, a i < b i := by
        by_contra hno; push Not at hno
        have hle : ∑ i, b i ≤ ∑ i, a i := Finset.sum_le_sum hno; omega
      rcases hex with ⟨i₀, _, hi₀⟩
      let a' : Fin M → ℕ := Function.update a i₀ (a i₀ + 1)
      have hab' : ∀ i, a' i ≤ b i := fun i ↦ by
        by_cases h : i = i₀
        · subst h; simp only [a', Function.update_self]; omega
        · simp [a', Function.update_of_ne h, hab i]
      have hsum' : ∑ i, a' i = ∑ i, a i + 1 := by
        dsimp only [a']
        rw [Finset.sum_update_of_mem (Finset.mem_univ i₀), Finset.sdiff_singleton_eq_erase]
        have h2 := Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀); omega
      rcases exists_nat_between_of_sum_eq d a' b S hab' (by omega) hSb with ⟨m, hm, hmS⟩
      refine ⟨m, fun i ↦ ⟨?_, (hm i).2⟩, hmS⟩
      have haa' : a i ≤ a' i := by
        by_cases h : i = i₀; · subst h; simp [a']
        · simp [a', Function.update_of_ne h]
      exact haa'.trans (hm i).1

/-- Every continuous allocation `cHat ∈ domainD M K` admits at least one integer rounding in
`feasibleP3 M n K cHat`. -/
theorem feasibleP3_nonempty {M n K : ℕ} {cHat : EuclideanSpace ℝ (Fin M)}
    (hc : cHat ∈ domainD M (K : ℝ)) :
    (feasibleP3 M n K cHat).Nonempty := by
  let a : Fin M → ℕ := fun i ↦ Int.toNat ⌊cHat i * (n : ℝ)⌋
  let b : Fin M → ℕ := fun i ↦ Int.toNat ⌈cHat i * (n : ℝ)⌉
  have hfa : ∀ i, (a i : ℤ) = ⌊cHat i * (n : ℝ)⌋ := fun i ↦
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr (mul_nonneg (hc.1 i).1 (Nat.cast_nonneg n)))
  have hcb : ∀ i, (b i : ℤ) = ⌈cHat i * (n : ℝ)⌉ := fun i ↦
    Int.toNat_of_nonneg ((Int.floor_nonneg.mpr (mul_nonneg (hc.1 i).1 (Nat.cast_nonneg n))).trans
      (Int.floor_le_ceil _))
  have hab : ∀ i, a i ≤ b i := fun i ↦
    Int.ofNat_le.mp (by rw [hfa i, hcb i]; exact Int.floor_le_ceil _)
  have hsum_x : ∑ i : Fin M, cHat i * (n : ℝ) = ((K * n : ℕ) : ℝ) := by
    rw [← Finset.sum_mul, hc.2, Nat.cast_mul]
  have haS : ∑ i, a i ≤ K * n := (Nat.cast_le (α := ℝ)).mp <| by
    rw [Nat.cast_sum, ← hsum_x]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : ((a i : ℤ) : ℝ) = (⌊cHat i * (n : ℝ)⌋ : ℝ) := Int.cast_inj.mpr (hfa i)
    exact (Int.cast_natCast (a i)).symm.trans_le (h1 ▸ Int.floor_le _)
  have hSb : K * n ≤ ∑ i, b i := (Nat.cast_le (α := ℝ)).mp <| by
    rw [Nat.cast_sum, ← hsum_x]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : ((b i : ℤ) : ℝ) = (⌈cHat i * (n : ℝ)⌉ : ℝ) := Int.cast_inj.mpr (hcb i)
    exact (h1 ▸ Int.le_ceil _).trans_eq (Int.cast_natCast (b i))
  rcases exists_nat_between_of_sum_eq (K * n - ∑ i, a i) a b (K * n) hab
      (Nat.add_sub_of_le haS) hSb with ⟨m, hm, hmS⟩
  exact ⟨m, fun i ↦ ⟨(hfa i).symm ▸ Int.ofNat_le.mpr (hm i).1,
    (hcb i).symm ▸ Int.ofNat_le.mpr (hm i).2⟩, hmS⟩

theorem scaleVec_mem_domainD_of_mem_feasibleP3 {M n K : ℕ} (hn : 1 ≤ n)
    {cHat : EuclideanSpace ℝ (Fin M)} (hc : cHat ∈ domainD M (K : ℝ))
    {m : Fin M → ℕ} (hm : m ∈ feasibleP3 M n K cHat) :
    scaleVec n m ∈ domainD M (K : ℝ) :=
  scaleVec_mem_domainD hn (feasibleP3_subset_feasibleP1 hc hm)

/-! ### Existence of Optimal Solutions for Exact, Continuous, and Rounded Problems -/

/-- Existence of an exact integer maximizer on `feasibleP1 M n K` whenever `K ≤ M`. -/
theorem exists_isMaxOn_feasibleP1 {M n K : ℕ} (H : (Fin M → ℕ) → ℝ) (hKM : K ≤ M) :
    ∃ nStar ∈ feasibleP1 M n K, IsMaxOn H (feasibleP1 M n K) nStar := by
  have hfin := feasibleP1_finite M n K
  have hne : hfin.toFinset.Nonempty :=
    (Set.Finite.toFinset_nonempty hfin).mpr (feasibleP1_nonempty_of_le hKM)
  rcases Finset.exists_max_image hfin.toFinset H hne with ⟨nStar, hnStar, hmax⟩
  exact ⟨nStar, (Set.Finite.mem_toFinset hfin).mp hnStar,
    fun m hm ↦ hmax m ((Set.Finite.mem_toFinset hfin).mpr hm)⟩

/-- Existence of a continuous maximizer on `domainD M K` for any continuous objective when
`0 ≤ K ≤ M`. -/
theorem exists_isMaxOn_domainD {M : ℕ} {K : ℝ} {G : EuclideanSpace ℝ (Fin M) → ℝ}
    (hK0 : 0 ≤ K) (hKM : K ≤ (M : ℝ)) (hcont : ContinuousOn G (domainD M K)) :
    ∃ cHat ∈ domainD M K, IsMaxOn G (domainD M K) cHat :=
  (isCompact_domainD M K).exists_isMaxOn ((domainD_nonempty_iff M K).mpr ⟨hK0, hKM⟩) hcont

/-- Every function differentiable at each point of `domainD M K` is continuous on `domainD M K` and
attains its maximum on `domainD M K` whenever `0 ≤ K ≤ M`. -/
theorem exists_isMaxOn_domainD_of_differentiableAt {M : ℕ} {K : ℝ}
    {G : EuclideanSpace ℝ (Fin M) → ℝ} (hK0 : 0 ≤ K) (hKM : K ≤ (M : ℝ))
    (hdiff : ∀ c ∈ domainD M K, DifferentiableAt ℝ G c) :
    ∃ cHat ∈ domainD M K, IsMaxOn G (domainD M K) cHat :=
  exists_isMaxOn_domainD hK0 hKM (fun c hc ↦ (hdiff c hc).continuousAt.continuousWithinAt)

/-- Existence of an optimal rounded integer allocation on `feasibleP3 M n K cHat` for any
`cHat ∈ domainD M K`. -/
theorem exists_isMaxOn_feasibleP3 {M n K : ℕ} (H : (Fin M → ℕ) → ℝ)
    {cHat : EuclideanSpace ℝ (Fin M)} (hc : cHat ∈ domainD M (K : ℝ)) :
    ∃ nCheck ∈ feasibleP3 M n K cHat, IsMaxOn H (feasibleP3 M n K cHat) nCheck := by
  have hfin := feasibleP3_finite M n K cHat
  have hne : hfin.toFinset.Nonempty :=
    (Set.Finite.toFinset_nonempty hfin).mpr (feasibleP3_nonempty hc)
  rcases Finset.exists_max_image hfin.toFinset H hne with ⟨nCheck, hnCheck, hmax⟩
  exact ⟨nCheck, (Set.Finite.mem_toFinset hfin).mp hnCheck,
    fun m hm ↦ hmax m ((Set.Finite.mem_toFinset hfin).mpr hm)⟩

/-! ### Cost of Approximation, Rounding Error, Gradient Bound, and Main Error Bound -/

/-- General approximation cost `|H nStar - H nCheck|` between two integer allocations. -/
noncomputable def approxCostGen {M : ℕ} (H : (Fin M → ℕ) → ℝ) (nStar nCheck : Fin M → ℕ) : ℝ :=
  |H nStar - H nCheck|

theorem approxCostGen_def {M : ℕ} (H : (Fin M → ℕ) → ℝ) (nStar nCheck : Fin M → ℕ) :
    approxCostGen H nStar nCheck = |H nStar - H nCheck| := by delta approxCostGen; rfl

@[simp, grind =]
theorem approxCostGen_self {M : ℕ} (H : (Fin M → ℕ) → ℝ) (m : Fin M → ℕ) :
    approxCostGen H m m = 0 := by simp [approxCostGen_def]

theorem approxCostGen_nonneg {M : ℕ} (H : (Fin M → ℕ) → ℝ) (nStar nCheck : Fin M → ℕ) :
    0 ≤ approxCostGen H nStar nCheck := abs_nonneg _

/-- Cost of approximation `C := |H(n^*) - H(\check{n})|` for the sample-maximum objective `objH`. -/
noncomputable def approxCost {M : ℕ} (f F : Fin M → ℝ → ℝ) (nStar nCheck : Fin M → ℕ) : ℝ :=
  approxCostGen (objH f F) nStar nCheck

theorem approxCost_def {M : ℕ} (f F : Fin M → ℝ → ℝ) (nStar nCheck : Fin M → ℕ) :
    approxCost f F nStar nCheck = |objH f F nStar - objH f F nCheck| := by
  delta approxCost approxCostGen; rfl

@[simp, grind =]
theorem approxCost_self {M : ℕ} (f F : Fin M → ℝ → ℝ) (m : Fin M → ℕ) :
    approxCost f F m m = 0 := by simp [approxCost_def]

theorem approxCost_nonneg {M : ℕ} (f F : Fin M → ℝ → ℝ) (nStar nCheck : Fin M → ℕ) :
    0 ≤ approxCost f F nStar nCheck := abs_nonneg _

theorem approxCost_comm {M : ℕ} (f F : Fin M → ℝ → ℝ) (nStar nCheck : Fin M → ℕ) :
    approxCost f F nStar nCheck = approxCost f F nCheck nStar := abs_sub_comm _ _

/-- Euclidean rounding error `e := ‖cHat - scaleVec n nCheck‖` in `EuclideanSpace ℝ (Fin M)`. -/
noncomputable def roundingError {M : ℕ} (n : ℕ) (cHat : EuclideanSpace ℝ (Fin M))
    (nCheck : Fin M → ℕ) : ℝ :=
  ‖cHat - scaleVec n nCheck‖

theorem roundingError_def {M : ℕ} (n : ℕ) (cHat : EuclideanSpace ℝ (Fin M))
    (nCheck : Fin M → ℕ) :
    roundingError n cHat nCheck = ‖cHat - scaleVec n nCheck‖ := by delta roundingError; rfl

theorem roundingError_nonneg {M : ℕ} (n : ℕ) (cHat : EuclideanSpace ℝ (Fin M))
    (nCheck : Fin M → ℕ) :
    0 ≤ roundingError n cHat nCheck := norm_nonneg _

/-- Supremum `Q_S := sup { ‖∇ G(c)‖ : c ∈ S }` of the Euclidean gradient norm over a subset
`S ⊆ EuclideanSpace ℝ (Fin M)`. -/
noncomputable def maxGradNormOn {M : ℕ} (G : EuclideanSpace ℝ (Fin M) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin M))) : ℝ :=
  sSup ((fun c ↦ ‖gradient G c‖) '' S)

theorem maxGradNormOn_def {M : ℕ} (G : EuclideanSpace ℝ (Fin M) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin M))) :
    maxGradNormOn G S = sSup ((fun c ↦ ‖gradient G c‖) '' S) := by delta maxGradNormOn; rfl

/-- Supremum `Q := sup { ‖∇ G(c)‖ : c ∈ domainD M K }` of the Euclidean gradient norm over the
continuous feasible domain. -/
noncomputable def maxGradNorm {M : ℕ} (G : EuclideanSpace ℝ (Fin M) → ℝ) (K : ℝ) : ℝ :=
  maxGradNormOn G (domainD M K)

theorem maxGradNorm_def {M : ℕ} (G : EuclideanSpace ℝ (Fin M) → ℝ) (K : ℝ) :
    maxGradNorm G K = sSup ((fun c ↦ ‖gradient G c‖) '' domainD M K) := by
  delta maxGradNorm maxGradNormOn; rfl

/-- The Euclidean norm of `gradient G c` equals the operator norm of `fderiv ℝ G c`. -/
theorem norm_gradient_eq_norm_fderiv {M : ℕ} (G : EuclideanSpace ℝ (Fin M) → ℝ)
    (c : EuclideanSpace ℝ (Fin M)) :
    ‖gradient G c‖ = ‖fderiv ℝ G c‖ :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin M))).symm.norm_map (fderiv ℝ G c)

theorem maxGradNormOn_nonneg {M : ℕ} (G : EuclideanSpace ℝ (Fin M) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin M))) : 0 ≤ maxGradNormOn G S := by
  rw [maxGradNormOn_def]
  exact Real.sSup_nonneg (by rintro _ ⟨c, _, rfl⟩; exact norm_nonneg _)

theorem maxGradNorm_nonneg {M : ℕ} (G : EuclideanSpace ℝ (Fin M) → ℝ) (K : ℝ) :
    0 ≤ maxGradNorm G K := maxGradNormOn_nonneg G (domainD M K)

theorem norm_gradient_le_maxGradNormOn {M : ℕ} {G : EuclideanSpace ℝ (Fin M) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin M))} (hbdd : BddAbove ((fun c ↦ ‖gradient G c‖) '' S))
    {c : EuclideanSpace ℝ (Fin M)} (hc : c ∈ S) :
    ‖gradient G c‖ ≤ maxGradNormOn G S := le_csSup hbdd (Set.mem_image_of_mem _ hc)

theorem norm_gradient_le_maxGradNorm {M : ℕ} {G : EuclideanSpace ℝ (Fin M) → ℝ} {K : ℝ}
    (hbdd : BddAbove ((fun c ↦ ‖gradient G c‖) '' domainD M K))
    {c : EuclideanSpace ℝ (Fin M)} (hc : c ∈ domainD M K) :
    ‖gradient G c‖ ≤ maxGradNorm G K := norm_gradient_le_maxGradNormOn hbdd hc

/-- When `c ↦ ‖gradient G c‖` is continuous on `domainD M K` and `0 ≤ K ≤ M`, its image is bounded
above and attains its maximum `maxGradNorm G K` at some point of `domainD M K`. -/
theorem bddAbove_norm_gradient_of_continuousOn {M : ℕ} {K : ℝ}
    {G : EuclideanSpace ℝ (Fin M) → ℝ}
    (hcont : ContinuousOn (fun c ↦ ‖gradient G c‖) (domainD M K)) :
    BddAbove ((fun c ↦ ‖gradient G c‖) '' domainD M K) :=
  ((isCompact_domainD M K).image_of_continuousOn hcont).bddAbove

theorem exists_isMaxOn_norm_gradient {M : ℕ} {K : ℝ} {G : EuclideanSpace ℝ (Fin M) → ℝ}
    (hK0 : 0 ≤ K) (hKM : K ≤ (M : ℝ))
    (hcont : ContinuousOn (fun c ↦ ‖gradient G c‖) (domainD M K)) :
    ∃ c₀ ∈ domainD M K,
      IsMaxOn (fun c ↦ ‖gradient G c‖) (domainD M K) c₀ ∧
        ‖gradient G c₀‖ = maxGradNorm G K := by
  have hne : (domainD M K).Nonempty := (domainD_nonempty_iff M K).mpr ⟨hK0, hKM⟩
  rcases (isCompact_domainD M K).exists_isMaxOn hne hcont with ⟨c₀, hc₀, hmax⟩
  refine ⟨c₀, hc₀, hmax, le_antisymm
    (norm_gradient_le_maxGradNorm (bddAbove_norm_gradient_of_continuousOn hcont) hc₀) ?_⟩
  rw [maxGradNorm_def]
  exact csSup_le (hne.image _) (by rintro _ ⟨c, hc, rfl⟩; exact hmax hc)

/-- Mean-value Lipschitz bound on any convex subset `S ⊆ EuclideanSpace ℝ (Fin M)`: if `G` is
differentiable on `S` with bounded gradient norm, then `|G x - G y| ≤ maxGradNormOn G S * ‖x - y‖`
for all `x, y ∈ S`. -/
theorem abs_sub_le_maxGradNormOn_mul_norm_sub {M : ℕ} {G : EuclideanSpace ℝ (Fin M) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin M))} (hS : Convex ℝ S)
    (hdiff : ∀ c ∈ S, DifferentiableAt ℝ G c)
    (hbdd : BddAbove ((fun c ↦ ‖gradient G c‖) '' S))
    {x y : EuclideanSpace ℝ (Fin M)} (hx : x ∈ S) (hy : y ∈ S) :
    |G x - G y| ≤ maxGradNormOn G S * ‖x - y‖ := by
  have hfderiv : ∀ c ∈ S, ‖fderiv ℝ G c‖ ≤ maxGradNormOn G S := fun c hc ↦ by
    rw [← norm_gradient_eq_norm_fderiv]; exact norm_gradient_le_maxGradNormOn hbdd hc
  simpa only [Real.norm_eq_abs] using hS.norm_image_sub_le_of_norm_fderiv_le hdiff hfderiv hy hx

/-- Mean-value Lipschitz bound on the convex domain `domainD M K`: if `G` is differentiable at
every point of `domainD M K` with bounded gradient norm, then `|G x - G y| ≤ maxGradNorm G K *
‖x - y‖` for all `x, y ∈ domainD M K`. -/
theorem abs_sub_le_maxGradNorm_mul_norm_sub {M : ℕ} {K : ℝ} {G : EuclideanSpace ℝ (Fin M) → ℝ}
    (hdiff : ∀ c ∈ domainD M K, DifferentiableAt ℝ G c)
    (hbdd : BddAbove ((fun c ↦ ‖gradient G c‖) '' domainD M K))
    {x y : EuclideanSpace ℝ (Fin M)} (hx : x ∈ domainD M K) (hy : y ∈ domainD M K) :
    |G x - G y| ≤ maxGradNorm G K * ‖x - y‖ :=
  abs_sub_le_maxGradNormOn_mul_norm_sub (convex_domainD M K) hdiff hbdd hx hy

/-- Localized general approximation-cost bound `|H nStar - H nCheck| ≤ Q_S * e` over any convex
subset `S ⊆ domainD M K` containing `cHat` and `scaleVec n nCheck`. -/
theorem approxCostGen_le_maxGradNormOn_mul_err {M n K : ℕ} (hn : 1 ≤ n)
    {G : EuclideanSpace ℝ (Fin M) → ℝ} {H : (Fin M → ℕ) → ℝ}
    (hGH : ∀ m ∈ feasibleP1 M n K, G (scaleVec n m) = H m)
    {S : Set (EuclideanSpace ℝ (Fin M))} (hS_conv : Convex ℝ S)
    {nStar : Fin M → ℕ} (hnStar_mem : nStar ∈ feasibleP1 M n K)
    (hnStar_max : IsMaxOn H (feasibleP1 M n K) nStar)
    {cHat : EuclideanSpace ℝ (Fin M)} (hcHat_mem : cHat ∈ domainD M (K : ℝ))
    (hcHat_max : IsMaxOn G (domainD M (K : ℝ)) cHat) (hcHat_S : cHat ∈ S)
    {nCheck : Fin M → ℕ} (hnCheck_mem : nCheck ∈ feasibleP3 M n K cHat)
    (hnCheck_S : scaleVec n nCheck ∈ S)
    (hdiff : ∀ c ∈ S, DifferentiableAt ℝ G c)
    (hbdd : BddAbove ((fun c ↦ ‖gradient G c‖) '' S)) :
    approxCostGen H nStar nCheck ≤ maxGradNormOn G S * roundingError n cHat nCheck := by
  have hnCheck_P1 : nCheck ∈ feasibleP1 M n K := feasibleP3_subset_feasibleP1 hcHat_mem hnCheck_mem
  have hta : H nCheck ≤ H nStar := hnStar_max hnCheck_P1
  have htb : H nStar ≤ G cHat :=
    (hGH nStar hnStar_mem).symm.trans_le (hcHat_max (scaleVec_mem_domainD hn hnStar_mem))
  have hC_le : approxCostGen H nStar nCheck ≤ |G cHat - G (scaleVec n nCheck)| := by
    rw [approxCostGen_def, abs_of_nonneg (sub_nonneg.mpr hta), hGH nCheck hnCheck_P1,
      abs_of_nonneg (sub_nonneg.mpr (hta.trans htb))]
    linarith
  exact hC_le.trans (abs_sub_le_maxGradNormOn_mul_norm_sub hS_conv hdiff hbdd hcHat_S hnCheck_S)

/-- General approximation-cost bound `|H nStar - H nCheck| ≤ Q * e` for any discrete objective `H`
and continuous relaxation `G` agreeing with `H` at scaled feasible points `scaleVec n m`. -/
theorem approxCostGen_le_maxGradNorm_mul_err {M n K : ℕ} (hn : 1 ≤ n)
    {G : EuclideanSpace ℝ (Fin M) → ℝ} {H : (Fin M → ℕ) → ℝ}
    (hGH : ∀ m ∈ feasibleP1 M n K, G (scaleVec n m) = H m)
    {nStar : Fin M → ℕ} (hnStar_mem : nStar ∈ feasibleP1 M n K)
    (hnStar_max : IsMaxOn H (feasibleP1 M n K) nStar)
    {cHat : EuclideanSpace ℝ (Fin M)} (hcHat_mem : cHat ∈ domainD M (K : ℝ))
    (hcHat_max : IsMaxOn G (domainD M (K : ℝ)) cHat)
    {nCheck : Fin M → ℕ} (hnCheck_mem : nCheck ∈ feasibleP3 M n K cHat)
    (hdiff : ∀ c ∈ domainD M (K : ℝ), DifferentiableAt ℝ G c)
    (hbdd : BddAbove ((fun c ↦ ‖gradient G c‖) '' domainD M (K : ℝ))) :
    approxCostGen H nStar nCheck ≤ maxGradNorm G (K : ℝ) * roundingError n cHat nCheck :=
  approxCostGen_le_maxGradNormOn_mul_err hn hGH (convex_domainD M (K : ℝ))
    hnStar_mem hnStar_max hcHat_mem hcHat_max hcHat_mem hnCheck_mem
    (scaleVec_mem_domainD_of_mem_feasibleP3 hn hcHat_mem hnCheck_mem) hdiff hbdd

/-- Localized approximation-cost bound for sample-maximum optimization over a convex interior
subset `S ⊆ domainD M K` containing `cHat` and `scaleVec n nCheck`. -/
theorem approxCost_le_maxGradNormOn_mul_err {M n K : ℕ} (f F : Fin M → ℝ → ℝ) (hn : 1 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin M))} (hS_conv : Convex ℝ S)
    {nStar : Fin M → ℕ} (hnStar_mem : nStar ∈ feasibleP1 M n K)
    (hnStar_max : IsMaxOn (objH f F) (feasibleP1 M n K) nStar)
    {cHat : EuclideanSpace ℝ (Fin M)} (hcHat_mem : cHat ∈ domainD M (K : ℝ))
    (hcHat_max : IsMaxOn (objG f F n) (domainD M (K : ℝ)) cHat) (hcHat_S : cHat ∈ S)
    {nCheck : Fin M → ℕ} (hnCheck_mem : nCheck ∈ feasibleP3 M n K cHat)
    (hnCheck_S : scaleVec n nCheck ∈ S)
    (hdiff : ∀ c ∈ S, DifferentiableAt ℝ (objG f F n) c)
    (hbdd : BddAbove ((fun c ↦ ‖gradient (objG f F n) c‖) '' S)) :
    approxCost f F nStar nCheck ≤
      maxGradNormOn (objG f F n) S * roundingError n cHat nCheck :=
  approxCostGen_le_maxGradNormOn_mul_err hn (fun m _ ↦ objG_scaleVec_eq_objH f F hn m) hS_conv
    hnStar_mem hnStar_max hcHat_mem hcHat_max hcHat_S hnCheck_mem hnCheck_S hdiff hbdd

/-- Main approximation-cost bound for sample-maximum optimization: if `objG f F n` is
differentiable at every point of `domainD M K` with bounded gradient norm, then the cost of
approximation `C = |H(n^*) - H(\check{n})|` satisfies `C ≤ Q * e`. -/
theorem approxCost_le_maxGradNorm_mul_err {M n K : ℕ} (f F : Fin M → ℝ → ℝ) (hn : 1 ≤ n)
    {nStar : Fin M → ℕ} (hnStar_mem : nStar ∈ feasibleP1 M n K)
    (hnStar_max : IsMaxOn (objH f F) (feasibleP1 M n K) nStar)
    {cHat : EuclideanSpace ℝ (Fin M)} (hcHat_mem : cHat ∈ domainD M (K : ℝ))
    (hcHat_max : IsMaxOn (objG f F n) (domainD M (K : ℝ)) cHat)
    {nCheck : Fin M → ℕ} (hnCheck_mem : nCheck ∈ feasibleP3 M n K cHat)
    (hdiff : ∀ c ∈ domainD M (K : ℝ), DifferentiableAt ℝ (objG f F n) c)
    (hbdd : BddAbove ((fun c ↦ ‖gradient (objG f F n) c‖) '' domainD M (K : ℝ))) :
    approxCost f F nStar nCheck ≤
      maxGradNorm (objG f F n) (K : ℝ) * roundingError n cHat nCheck :=
  approxCostGen_le_maxGradNorm_mul_err hn (fun m _ ↦ objG_scaleVec_eq_objH f F hn m)
    hnStar_mem hnStar_max hcHat_mem hcHat_max hnCheck_mem hdiff hbdd

/-! ### Coordinate Rounding Bounds and Asymptotics as `n → ∞` -/

/-- Every integer allocation `m ∈ feasibleP3 M n K cHat` satisfies the two-sided coordinate bound
`cHat_i - 1 / n ≤ m_i / n ≤ cHat_i + 1 / n` for `n ≥ 1`. -/
theorem scaleVec_mem_Icc_of_mem_feasibleP3 {M n K : ℕ} (hn : 1 ≤ n)
    {cHat : EuclideanSpace ℝ (Fin M)} {m : Fin M → ℕ} (hm : m ∈ feasibleP3 M n K cHat)
    (i : Fin M) :
    cHat i - 1 / (n : ℝ) ≤ scaleVec n m i ∧ scaleVec n m i ≤ cHat i + 1 / (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [scaleVec_apply]
  constructor
  · have h1 : cHat i * (n : ℝ) - 1 ≤ (⌊cHat i * (n : ℝ)⌋ : ℝ) :=
      le_of_lt (Int.sub_one_lt_floor _)
    have h2 : (⌊cHat i * (n : ℝ)⌋ : ℝ) ≤ (m i : ℝ) := by exact_mod_cast (hm.1 i).1
    have h3 : (cHat i - 1 / (n : ℝ)) * (n : ℝ) = cHat i * (n : ℝ) - 1 := by
      rw [sub_mul, one_div_mul_cancel hnpos.ne']
    exact (le_div_iff₀ hnpos).mpr (by linarith)
  · have h1 : (m i : ℝ) ≤ (⌈cHat i * (n : ℝ)⌉ : ℝ) := by exact_mod_cast (hm.1 i).2
    have h2 : (⌈cHat i * (n : ℝ)⌉ : ℝ) ≤ cHat i * (n : ℝ) + 1 :=
      le_of_lt (Int.ceil_lt_add_one _)
    have h3 : (cHat i + 1 / (n : ℝ)) * (n : ℝ) = cHat i * (n : ℝ) + 1 := by
      rw [add_mul, one_div_mul_cancel hnpos.ne']
    exact (div_le_iff₀ hnpos).mpr (by linarith)

theorem abs_sub_scaleVec_le_inv {M n K : ℕ} (hn : 1 ≤ n)
    {cHat : EuclideanSpace ℝ (Fin M)} {m : Fin M → ℕ} (hm : m ∈ feasibleP3 M n K cHat)
    (i : Fin M) :
    |cHat i - scaleVec n m i| ≤ 1 / (n : ℝ) := by
  have h := scaleVec_mem_Icc_of_mem_feasibleP3 hn hm i
  rw [abs_le]
  constructor <;> linarith

/-- The Euclidean rounding error `e = ‖cHat - scaleVec n m‖` of any `m ∈ feasibleP3 M n K cHat` is
at most `√M / n` for `n ≥ 1`. -/
theorem roundingError_le_sqrt_div {M n K : ℕ} (hn : 1 ≤ n)
    {cHat : EuclideanSpace ℝ (Fin M)} {m : Fin M → ℕ} (hm : m ∈ feasibleP3 M n K cHat) :
    roundingError n cHat m ≤ √(M : ℝ) / (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrhs_nn : 0 ≤ √(M : ℝ) / (n : ℝ) := div_nonneg (Real.sqrt_nonneg M) hnpos.le
  rw [roundingError_def, ← sq_le_sq₀ (norm_nonneg _) hrhs_nn, EuclideanSpace.real_norm_sq_eq,
    div_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
  calc
    ∑ i : Fin M, ((cHat - scaleVec n m) i) ^ 2
      ≤ ∑ _ : Fin M, (1 / (n : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum (fun i _ ↦ ?_)
        rw [PiLp.sub_apply, ← sq_abs]
        have habs := abs_sub_scaleVec_le_inv hn hm i
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = (M : ℝ) / (n : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Localized quantitative `O(1 / n)` approximation-cost bound `C ≤ Q_S * (√M / n)` on a convex
subset `S ⊆ domainD M K` containing `cHat` and `scaleVec n nCheck`. -/
theorem approxCost_le_maxGradNormOn_mul_sqrt_div {M n K : ℕ} (f F : Fin M → ℝ → ℝ) (hn : 1 ≤ n)
    {S : Set (EuclideanSpace ℝ (Fin M))} (hS_conv : Convex ℝ S)
    {nStar : Fin M → ℕ} (hnStar_mem : nStar ∈ feasibleP1 M n K)
    (hnStar_max : IsMaxOn (objH f F) (feasibleP1 M n K) nStar)
    {cHat : EuclideanSpace ℝ (Fin M)} (hcHat_mem : cHat ∈ domainD M (K : ℝ))
    (hcHat_max : IsMaxOn (objG f F n) (domainD M (K : ℝ)) cHat) (hcHat_S : cHat ∈ S)
    {nCheck : Fin M → ℕ} (hnCheck_mem : nCheck ∈ feasibleP3 M n K cHat)
    (hnCheck_S : scaleVec n nCheck ∈ S)
    (hdiff : ∀ c ∈ S, DifferentiableAt ℝ (objG f F n) c)
    (hbdd : BddAbove ((fun c ↦ ‖gradient (objG f F n) c‖) '' S)) :
    approxCost f F nStar nCheck ≤
      maxGradNormOn (objG f F n) S * (√(M : ℝ) / (n : ℝ)) := by
  calc
    approxCost f F nStar nCheck
      ≤ maxGradNormOn (objG f F n) S * roundingError n cHat nCheck :=
        approxCost_le_maxGradNormOn_mul_err f F hn hS_conv hnStar_mem hnStar_max hcHat_mem
          hcHat_max hcHat_S hnCheck_mem hnCheck_S hdiff hbdd
    _ ≤ maxGradNormOn (objG f F n) S * (√(M : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (roundingError_le_sqrt_div hn hnCheck_mem)
          (maxGradNormOn_nonneg _ _)

/-- Quantitative `O(1 / n)` approximation-cost bound `C ≤ Q * (√M / n)`. -/
theorem approxCost_le_maxGradNorm_mul_sqrt_div {M n K : ℕ} (f F : Fin M → ℝ → ℝ) (hn : 1 ≤ n)
    {nStar : Fin M → ℕ} (hnStar_mem : nStar ∈ feasibleP1 M n K)
    (hnStar_max : IsMaxOn (objH f F) (feasibleP1 M n K) nStar)
    {cHat : EuclideanSpace ℝ (Fin M)} (hcHat_mem : cHat ∈ domainD M (K : ℝ))
    (hcHat_max : IsMaxOn (objG f F n) (domainD M (K : ℝ)) cHat)
    {nCheck : Fin M → ℕ} (hnCheck_mem : nCheck ∈ feasibleP3 M n K cHat)
    (hdiff : ∀ c ∈ domainD M (K : ℝ), DifferentiableAt ℝ (objG f F n) c)
    (hbdd : BddAbove ((fun c ↦ ‖gradient (objG f F n) c‖) '' domainD M (K : ℝ))) :
    approxCost f F nStar nCheck ≤
      maxGradNorm (objG f F n) (K : ℝ) * (√(M : ℝ) / (n : ℝ)) :=
  approxCost_le_maxGradNormOn_mul_sqrt_div f F hn (convex_domainD M (K : ℝ)) hnStar_mem
    hnStar_max hcHat_mem hcHat_max hcHat_mem hnCheck_mem
    (scaleVec_mem_domainD_of_mem_feasibleP3 hn hcHat_mem hnCheck_mem) hdiff hbdd

/-- The Euclidean rounding error `e_n = ‖cHat_n - \check{c}_n‖` converges to `0` as `n → ∞`. -/
theorem tendsto_roundingError_atTop_zero {M K : ℕ}
    {cHat : ℕ → EuclideanSpace ℝ (Fin M)} {nCheck : ℕ → Fin M → ℕ}
    (hmem : ∀ᶠ n in atTop, nCheck n ∈ feasibleP3 M n K (cHat n)) :
    Tendsto (fun n ↦ roundingError n (cHat n) (nCheck n)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ √(M : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := √(M : ℝ))).mul hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun n ↦ roundingError_nonneg n (cHat n) (nCheck n))) ?_
  filter_upwards [eventually_ge_atTop 1, hmem] with n hn hm
  exact roundingError_le_sqrt_div hn hm

/-- For a differentiable objective `G` with bounded gradient on `domainD M K`, the discretization
approximation cost converges to `0` as `n → ∞`. -/
theorem tendsto_approxCostGen_atTop_zero {M K : ℕ}
    {G : EuclideanSpace ℝ (Fin M) → ℝ}
    (hdiff : ∀ c ∈ domainD M (K : ℝ), DifferentiableAt ℝ G c)
    (hbdd : BddAbove ((fun c ↦ ‖gradient G c‖) '' domainD M (K : ℝ)))
    {nStar : ℕ → Fin M → ℕ}
    (hnStar_mem : ∀ᶠ n in atTop, nStar n ∈ feasibleP1 M n K)
    (hnStar_max : ∀ᶠ n in atTop, IsMaxOn (fun m ↦ G (scaleVec n m)) (feasibleP1 M n K) (nStar n))
    {cHat : ℕ → EuclideanSpace ℝ (Fin M)}
    (hcHat_mem : ∀ᶠ n in atTop, cHat n ∈ domainD M (K : ℝ))
    (hcHat_max : ∀ᶠ n in atTop, IsMaxOn G (domainD M (K : ℝ)) (cHat n))
    {nCheck : ℕ → Fin M → ℕ}
    (hnCheck_mem : ∀ᶠ n in atTop, nCheck n ∈ feasibleP3 M n K (cHat n)) :
    Tendsto (fun n ↦ approxCostGen (fun m ↦ G (scaleVec n m)) (nStar n) (nCheck n))
      atTop (𝓝 0) := by
  have herr := tendsto_roundingError_atTop_zero hnCheck_mem
  have hprod : Tendsto (fun n ↦ maxGradNorm G (K : ℝ) * roundingError n (cHat n) (nCheck n))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := maxGradNorm G (K : ℝ))).mul herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod
    (Eventually.of_forall (fun n ↦ approxCostGen_nonneg _ _ _)) ?_
  filter_upwards [eventually_ge_atTop 1, hnStar_mem, hnStar_max, hcHat_mem, hcHat_max,
    hnCheck_mem] with n hn hsm hsx hcm hcx hck
  exact approxCostGen_le_maxGradNorm_mul_err hn (fun _ _ ↦ rfl) hsm hsx hcm hcx hck hdiff hbdd

/-- Asymptotic vanishing `C_n → 0` for `approxCost` whenever `maxGradNormOn (objG f F n) S / n → 0`
as `n → ∞` on a convex subset `S ⊆ domainD M K` eventually containing `cHat n` and
`scaleVec n (nCheck n)`. -/
theorem tendsto_approxCost_atTop_zero {M K : ℕ} (f F : Fin M → ℝ → ℝ)
    {S : Set (EuclideanSpace ℝ (Fin M))} (hS_conv : Convex ℝ S)
    {nStar : ℕ → Fin M → ℕ}
    (hnStar_mem : ∀ᶠ n in atTop, nStar n ∈ feasibleP1 M n K)
    (hnStar_max : ∀ᶠ n in atTop, IsMaxOn (objH f F) (feasibleP1 M n K) (nStar n))
    {cHat : ℕ → EuclideanSpace ℝ (Fin M)}
    (hcHat_mem : ∀ᶠ n in atTop, cHat n ∈ domainD M (K : ℝ))
    (hcHat_max : ∀ᶠ n in atTop, IsMaxOn (objG f F n) (domainD M (K : ℝ)) (cHat n))
    (hcHat_S : ∀ᶠ n in atTop, cHat n ∈ S)
    {nCheck : ℕ → Fin M → ℕ}
    (hnCheck_mem : ∀ᶠ n in atTop, nCheck n ∈ feasibleP3 M n K (cHat n))
    (hnCheck_S : ∀ᶠ n in atTop, scaleVec n (nCheck n) ∈ S)
    (hdiff : ∀ᶠ n in atTop, ∀ c ∈ S, DifferentiableAt ℝ (objG f F n) c)
    (hbdd : ∀ᶠ n in atTop, BddAbove ((fun c ↦ ‖gradient (objG f F n) c‖) '' S))
    (hQ : Tendsto (fun n : ℕ ↦ maxGradNormOn (objG f F n) S / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ approxCost f F (nStar n) (nCheck n)) atTop (𝓝 0) := by
  have hupper : Tendsto
      (fun n : ℕ ↦ (maxGradNormOn (objG f F n) S / (n : ℝ)) * √(M : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hQ.mul (tendsto_const_nhds (x := √(M : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall (fun n ↦ approxCost_nonneg f F (nStar n) (nCheck n))) ?_
  filter_upwards [eventually_ge_atTop 1, hnStar_mem, hnStar_max, hcHat_mem, hcHat_max, hcHat_S,
    hnCheck_mem, hnCheck_S, hdiff, hbdd] with n hn hsm hsx hcm hcx hcs hck hcks hdf hbd
  exact (approxCost_le_maxGradNormOn_mul_sqrt_div f F hn hS_conv hsm hsx hcm hcx hcs hck hcks hdf
    hbd).trans_eq (by ring)

end Papers.arxiv_2402_02059

end

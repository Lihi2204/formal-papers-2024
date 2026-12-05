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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2402_02059.Decoupling
public import Papers.arxiv_2402_02059.Defs
public import Papers.arxiv_2402_02059.Maximization
public import Papers.arxiv_2402_02059.Schedule
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Analytical Examples and Computational Benchmark for Multi-Sequence Prophet Inequalities

This module formalizes the analytical Lagrange-multiplier examples and computational benchmark
instantiation for `arXiv:2402.02059v1` under standard Lean axioms.

Specifically, we formalize:
1. **Uniform distributions `U[a_i, b_i]` (`0 ≤ a_i < b_i`)**: bridge between
   `TauCeti.Probability.uniformPDFReal` / `TauCeti.Probability.uniformMeasure` and
   `IsNonnegDensity` / `densityMeasure` / `densityCDF`, closed-form continuous and discrete
   objectives `singleG` and `singleH`, closed-form Lagrange-multiplier allocation `uniformOptimalC`,
   budget-sum and variance-monotonicity identities, and global concavity optimality on
   `domainD M K`.
2. **Gaussian distributions `N(μ_i, σ_i^2)` via Blom's approximation**: Blom-approximated
   objectives `gaussianApproxObj` and `gaussianBlomObj`, the repaired Lagrange-multiplier
   allocation `gaussianOptimalC`, budget-sum and variance-monotonicity properties, global
   convexity optimality on `domainD M K`, and a non-degenerate distinct-variance witness.
3. **Three-sequence uniform computational benchmark (`M = 3`, `n = 5, ..., 10`, `K ∈ {1, 2}`)**:
   the equal-mean, strictly ordered-variance family `U[0, 3]`, `U[0.5, 2.5]`, `U[1, 2]`, interior
   feasibility and global optimality of `uniformOptimalC`, instantiation of `IsMultiSeqModel` via
   `productMultiSeq` / `productMultiSeqMeasure`, atomless marginal law identification with
   `densityMeasure`, decoupled Single-DP and PI-thresholding `0.745`-approximation policy
   existence, finite-`n` `O(1 / n)` and `O(1 / n^2)` approximation-cost guarantees, and asymptotic
   convergence `C_n → 0` as `n → ∞` for optimal exact and rounded allocation sequences.

## Main declarations

* `Papers.arxiv_2402_02059.sum_seqMaxReward_eq_objH_of_mem_feasibleP1`: bridge from
  `seqMaxReward` to `objH` over `feasibleP1 M n K`.
* `Papers.arxiv_2402_02059.isNonnegDensity_uniformPDFReal`,
  `Papers.arxiv_2402_02059.densityMeasure_uniformPDFReal_eq_uniformMeasure`,
  `Papers.arxiv_2402_02059.densityCDF_uniformPDFReal_eq_cdf`,
  `Papers.arxiv_2402_02059.singleG_uniformPDFReal_eq`,
  `Papers.arxiv_2402_02059.singleH_uniformPDFReal_eq`: bridge from canonical
  `TauCeti.Probability.uniformPDFReal` / `uniformMeasure` to `densityMeasure` / `densityCDF` and
  closed-form continuous and discrete sample-maximum objectives.
* `Papers.arxiv_2402_02059.uniformOptimalC`,
  `Papers.arxiv_2402_02059.sum_uniformOptimalC_eq`,
  `Papers.arxiv_2402_02059.uniformOptimalC_mono_span`,
  `Papers.arxiv_2402_02059.uniformOptimalC_mono_variance`,
  `Papers.arxiv_2402_02059.isMaxOn_objG_uniformOptimalC`,
  `Papers.arxiv_2402_02059.exists_zeroUniform_approxCost_bound`: closed-form Lagrange
  allocation for uniform sequences, variance monotonicity, exact global optimality on
  `domainD M K`, and non-degenerate `M = 2, K = 1` global Theorem IV.1 witness on `U[0, b_i]`.
* `Papers.arxiv_2402_02059.gaussianApproxObj`,
  `Papers.arxiv_2402_02059.gaussianBlomObj`,
  `Papers.arxiv_2402_02059.gaussianOptimalC`,
  `Papers.arxiv_2402_02059.sum_gaussianOptimalC_eq`,
  `Papers.arxiv_2402_02059.gaussianOptimalC_mono_sigma`,
  `Papers.arxiv_2402_02059.gaussianOptimalC_mono_variance`,
  `Papers.arxiv_2402_02059.isMinOn_gaussianApproxObj_gaussianOptimalC`,
  `Papers.arxiv_2402_02059.isMinOn_gaussianBlomObj_gaussianOptimalC`,
  `Papers.arxiv_2402_02059.exists_gaussianOptimalC_distinct_witness`: Blom-approximated Gaussian
  objectives, repaired Lagrange allocation, variance monotonicity, global optimality on
  `domainD M K`, and distinct-variance witness.
* `Papers.arxiv_2402_02059.benchmarkUniformA`,
  `Papers.arxiv_2402_02059.benchmarkUniformB`,
  `Papers.arxiv_2402_02059.benchmarkUniform_mean_eq_integral`,
  `Papers.arxiv_2402_02059.benchmarkUniform_variance_strictAnti`,
  `Papers.arxiv_2402_02059.uniformOptimalC_benchmarkUniform_mem_domainD`,
  `Papers.arxiv_2402_02059.isMultiSeqModel_benchmarkUniform`,
  `Papers.arxiv_2402_02059.nullSingletonClass_uniformMeasure`,
  `Papers.arxiv_2402_02059.map_benchmarkUniform_eq_uniformMeasure`,
  `Papers.arxiv_2402_02059.map_benchmarkUniform_eq_densityMeasure`,
  `Papers.arxiv_2402_02059.nullSingletonClass_map_benchmarkUniform`,
  `Papers.arxiv_2402_02059.exists_decoupled_policies_benchmarkUniform`,
  `Papers.arxiv_2402_02059.exists_decoupled_policies_sup_benchmarkUniform`,
  `Papers.arxiv_2402_02059.exists_benchmarkUniform_approxCost_bound`,
  `Papers.arxiv_2402_02059.benchmarkUniform_approxCost_le`,
  `Papers.arxiv_2402_02059.tendsto_benchmarkUniform_approxCost_atTop_zero`,
  `Papers.arxiv_2402_02059.exists_tendsto_benchmarkUniform_approxCost_atTop_zero`: Section V
  three-sequence uniform benchmark instantiation, decoupled policy bounds, finite-`n` bounds, and
  `C_n → 0` asymptotics.

## Source correspondence

* `multi_prophet.tex`, Section IV.B–C ("Problem P_2" and "Uniform
  densities example", lines 313–317, 352–357, 395–405, Eq. `(25)` / `\eqref{q}`, Eq. `(32)` /
  `\eqref{hc1}`): `sum_seqMaxReward_eq_objH_of_mem_feasibleP1`,
  `isNonnegDensity_uniformPDFReal`, `singleG_uniformPDFReal_eq`, `singleH_uniformPDFReal_eq`,
  `uniformOptimalC`, `sum_uniformOptimalC_eq`, `uniformOptimalC_mono_span`,
  `uniformOptimalC_mono_variance`, `isMaxOn_objG_uniformOptimalC`,
  `exists_zeroUniform_approxCost_bound`.
* `multi_prophet.tex`, Section IV.D ("Gaussian densities example",
  lines 406–420, unnumbered Blom display at lines 408–410, Eq. `(33)`, Eq. `(34)` / `\eqref{hc2}`):
  `gaussianApproxObj`, `gaussianBlomObj`, `gaussianOptimalC`, `sum_gaussianOptimalC_eq`,
  `gaussianOptimalC_mono_sigma`, `gaussianOptimalC_mono_variance`,
  `isMinOn_gaussianApproxObj_gaussianOptimalC`, `isMinOn_gaussianBlomObj_gaussianOptimalC`,
  `exists_gaussianOptimalC_distinct_witness`.
* `multi_prophet.tex`, Section V ("Computational examples",
  lines 421–441): `benchmarkUniformA`, `benchmarkUniformB`,
  `benchmarkUniform_mean_eq_integral`, `benchmarkUniform_variance_strictAnti`,
  `uniformOptimalC_benchmarkUniform_mem_domainD`, `isMultiSeqModel_benchmarkUniform`,
  `nullSingletonClass_uniformMeasure`, `map_benchmarkUniform_eq_uniformMeasure`,
  `map_benchmarkUniform_eq_densityMeasure`, `nullSingletonClass_map_benchmarkUniform`,
  `exists_decoupled_policies_benchmarkUniform`, `exists_decoupled_policies_sup_benchmarkUniform`,
  `exists_benchmarkUniform_approxCost_bound`,
  `benchmarkUniform_approxCost_le`, `tendsto_benchmarkUniform_approxCost_atTop_zero`,
  `exists_tendsto_benchmarkUniform_approxCost_atTop_zero`.

## Formalization notes

See `Papers/arxiv_2402_02059/Errata.lean` and `Papers/arxiv_2402_02059/README.md`
(`## Formalization Notes`) for machine-checked counterexamples and repairs of the Section IV.B
boundary `c_i = 0` behavior and the Section IV.D convex Blom objective (`max` vs `min` in
Eq. `(33)`) and missing `- 0.25 / n` shift in Eq. `(34)` (`\eqref{hc2}`).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped Topology Gradient

namespace Papers.arxiv_2402_02059

/-- Bridge from `seqMaxReward` to `objH` over `feasibleP1 M n K` when sequence `i` has marginal law
`densityMeasure (f i)`. -/
theorem sum_seqMaxReward_eq_objH_of_mem_feasibleP1 {Ω : Type*} [MeasurableSpace Ω] {M n K : ℕ}
    {X : Fin M → Fin n → Ω → ℝ} {P : Measure Ω} (hModel : IsMultiSeqModel X P)
    {f : Fin M → ℝ → ℝ} (hf : ∀ i, IsNonnegDensity (f i)) {j₀ : Fin n}
    (hmap : ∀ i, P.map (X i j₀) = densityMeasure (f i))
    {c : Fin M → ℕ} (hc : c ∈ feasibleP1 M n K) :
    (∑ i : Fin M, seqMaxReward X P i (c i)) = objH f (fun i ↦ densityCDF (f i)) c := by
  rw [objH_eq_sum_singleH]
  exact Finset.sum_congr rfl fun i _ ↦
    seqMaxReward_eq_singleH hModel (hf i) (hmap i) ((mem_feasibleP1_iff.mp hc).1 i)

/-! ### 1. Uniform Densities Example -/

private theorem uniformPDFReal_eq_indicator (a b : ℝ) :
    uniformPDFReal a b = (Ioc a b).indicator (fun _ ↦ (b - a)⁻¹) := by
  ext x
  by_cases hx : x ∈ Ioc a b
  · rw [uniformPDFReal_of_mem hx, indicator_of_mem hx]
  · rw [uniformPDFReal_of_notMem hx, indicator_of_notMem hx]

/-- For `0 ≤ a < b`, `TauCeti.Probability.uniformPDFReal a b` is a non-negative probability
density on `[0, ∞)`. -/
theorem isNonnegDensity_uniformPDFReal {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    IsNonnegDensity (uniformPDFReal a b) := by
  have hsub : Ioc a b ⊆ Ici (0 : ℝ) := fun _ hx ↦ ha.trans hx.1.le
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [isNonnegDensity_iff, uniformPDFReal_eq_indicator]
  refine ⟨fun x _ ↦ indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr hba.le) x, ?_, ?_⟩
  · rw [integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet, inter_eq_left.mpr hsub]
    exact integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (hC := eNorm_ne_top)
  · rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub, setIntegral_const,
      Real.volume_real_Ioc_of_le hab.le, smul_eq_mul, mul_inv_cancel₀ hba.ne']

/-- For `0 ≤ a`, `densityMeasure (uniformPDFReal a b)` coincides with the canonical
`TauCeti.Probability.uniformMeasure a b`. -/
theorem densityMeasure_uniformPDFReal_eq_uniformMeasure {a b : ℝ} (ha : 0 ≤ a) :
    densityMeasure (uniformPDFReal a b) = uniformMeasure a b := by
  rw [densityMeasure_def, uniformMeasure_eq_withDensity]
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs,
    inter_comm s (Ici (0 : ℝ)), ← setLIntegral_indicator measurableSet_Ici]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [uniformPDF_eq_ofReal_uniformPDFReal]
  by_cases hx : x ∈ Ici (0 : ℝ)
  · rw [indicator_of_mem hx]
  · have hnot : x ∉ Ioc a b := fun hmem ↦ hx (ha.trans hmem.1.le)
    rw [indicator_of_notMem hx, uniformPDFReal_of_notMem hnot, ENNReal.ofReal_zero]

/-- For `0 ≤ a < b`, `densityCDF (uniformPDFReal a b)` coincides with
`ProbabilityTheory.cdf (uniformMeasure a b)`. -/
theorem densityCDF_uniformPDFReal_eq_cdf {a b : ℝ} (ha : 0 ≤ a) :
    densityCDF (uniformPDFReal a b) = cdf (uniformMeasure a b) := by
  ext x
  rw [densityCDF_apply, densityMeasure_uniformPDFReal_eq_uniformMeasure ha]

/-- For `0 ≤ a < b` and `x ≤ a`, `densityCDF (uniformPDFReal a b) x = 0`. -/
theorem densityCDF_uniformPDFReal_of_le_left {a b x : ℝ} (ha : 0 ≤ a) (hab : a < b) (hx : x ≤ a) :
    densityCDF (uniformPDFReal a b) x = 0 := by
  rw [densityCDF_uniformPDFReal_eq_cdf ha, cdf_uniformMeasure hab x]
  simp [hx]

/-- For `0 ≤ a < b` and `x ∈ [a, b]`, `densityCDF (uniformPDFReal a b) x = (x - a) / (b - a)`. -/
theorem densityCDF_uniformPDFReal_of_mem_Icc {a b x : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hx : x ∈ Icc a b) :
    densityCDF (uniformPDFReal a b) x = (x - a) / (b - a) := by
  rw [densityCDF_uniformPDFReal_eq_cdf ha, cdf_uniformMeasure hab x]
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp
  · rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · simp [(not_le.mpr hax), (sub_pos.mpr hab).ne']
    · simp [not_le.mpr hax, not_le.mpr hxb]

/-- For `0 ≤ a < b` and `b ≤ x`, `densityCDF (uniformPDFReal a b) x = 1`. -/
theorem densityCDF_uniformPDFReal_of_ge_right {a b x : ℝ} (ha : 0 ≤ a) (hab : a < b) (hx : b ≤ x) :
    densityCDF (uniformPDFReal a b) x = 1 := by
  rw [densityCDF_uniformPDFReal_eq_cdf ha, cdf_uniformMeasure hab x]
  simp [not_le.mpr (hab.trans_le hx), hx]

private theorem integral_Ioc_uniform_rpow_eq {a b p : ℝ} (hab : a < b) (hp : 0 < p) :
    ∫ x in Ioc a b, x * ((x - a) / (b - a)) ^ (p - 1) * (b - a)⁻¹ =
      (b - (b - a) / (p + 1)) / p := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [← intervalIntegral.integral_of_le hab.le]
  have hsub : ∫ x in a..b, x * ((x - a) / (b - a)) ^ (p - 1) * (b - a)⁻¹ =
      ∫ t in (0 : ℝ)..(b - a), (a + t) * (t / (b - a)) ^ (p - 1) * (b - a)⁻¹ := by
    simpa [add_sub_cancel_left] using (intervalIntegral.integral_comp_add_left
      (fun x : ℝ ↦ x * ((x - a) / (b - a)) ^ (p - 1) * (b - a)⁻¹) a
      (a := (0 : ℝ)) (b := b - a)).symm
  have hscale : ∫ t in (0 : ℝ)..(b - a), (a + t) * (t / (b - a)) ^ (p - 1) * (b - a)⁻¹ =
      ∫ u in (0 : ℝ)..1, (a + (b - a) * u) * u ^ (p - 1) := by
    have hinv := intervalIntegral.inv_mul_integral_comp_div (a := (0 : ℝ)) (b := b - a)
      (f := fun u : ℝ ↦ (a + (b - a) * u) * u ^ (p - 1)) (b - a)
    rw [zero_div, div_self hba.ne'] at hinv
    rw [← hinv, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [mul_div_cancel₀ t hba.ne']; ring
  have hsplit : ∫ u in (0 : ℝ)..1, (a + (b - a) * u) * u ^ (p - 1) =
      (∫ u in (0 : ℝ)..1, a * u ^ (p - 1)) + ∫ u in (0 : ℝ)..1, (b - a) * u ^ p := by
    rw [← intervalIntegral.integral_add
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul a)
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (b - a))]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · simp [Real.zero_rpow hp.ne']
    · have hpow : u ^ p = u ^ (1 : ℝ) * u ^ (p - 1) := by
        rw [← Real.rpow_add hu0]; ring_nf
      rw [hpow, Real.rpow_one]; ring
  have hint1 : ∫ u in (0 : ℝ)..1, a * u ^ (p - 1) = a / p := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < p - 1)),
      Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]; ring
  have hint2 : ∫ u in (0 : ℝ)..1, (b - a) * u ^ p = (b - a) / (p + 1) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < p)),
      Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]; ring
  rw [hsub, hscale, hsplit, hint1, hint2]
  field_simp [hp.ne', (by linarith : p + 1 ≠ 0)]; ring

/-- Closed-form single-sequence continuous objective `singleG` for `U[a, b]` (`0 ≤ a < b`) when
`0 < c * n`: `singleG = b - (b - a) / (c * n + 1)`. -/
theorem singleG_uniformPDFReal_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {n : ℕ} {c : ℝ}
    (hcn : 0 < c * (n : ℝ)) :
    singleG (uniformPDFReal a b) (densityCDF (uniformPDFReal a b)) n c =
      b - (b - a) / (c * (n : ℝ) + 1) := by
  rw [singleG_def]
  have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun _ hx ↦ ha.trans_lt hx.1
  have heq :
      (fun x ↦ x * (densityCDF (uniformPDFReal a b) x) ^ (c * (n : ℝ) - 1) *
        uniformPDFReal a b x) =
        (Ioc a b).indicator
          (fun x ↦ x * ((x - a) / (b - a)) ^ (c * (n : ℝ) - 1) * (b - a)⁻¹) := by
    ext x
    by_cases hx : x ∈ Ioc a b
    · rw [indicator_of_mem hx,
        densityCDF_uniformPDFReal_of_mem_Icc ha hab (Ioc_subset_Icc_self hx),
        uniformPDFReal_of_mem hx]
    · rw [indicator_of_notMem hx, uniformPDFReal_of_notMem hx, mul_zero]
  rw [heq, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr hsub,
    integral_Ioc_uniform_rpow_eq hab hcn, mul_div_cancel₀ _ hcn.ne']

/-- Upper bound `singleG ≤ b - (b - a) / (c * n + 1)` holding for all `0 ≤ c` (including the
boundary `c = 0`, where `singleG = 0 ≤ a = b - (b - a) / (0 * n + 1)`). -/
theorem singleG_uniformPDFReal_le {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (n : ℕ) {c : ℝ}
    (hc : 0 ≤ c) :
    singleG (uniformPDFReal a b) (densityCDF (uniformPDFReal a b)) n c ≤
      b - (b - a) / (c * (n : ℝ) + 1) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [singleG_zero_right, zero_mul, zero_add, div_one, sub_sub_cancel]
    exact ha
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp only [singleG_zero_left, Nat.cast_zero, mul_zero, zero_add, div_one, sub_sub_cancel]
      exact ha
    · have hcn : 0 < c * (n : ℝ) := mul_pos hc_pos (Nat.cast_pos.mpr hn_pos)
      exact (singleG_uniformPDFReal_eq ha hab hcn).le

/-- Closed-form single-sequence discrete objective `singleH` for `U[a, b]` (`0 ≤ a < b`) and
`1 ≤ m`: `singleH = b - (b - a) / (m + 1)`. -/
theorem singleH_uniformPDFReal_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {m : ℕ} (hm : 1 ≤ m) :
    singleH (uniformPDFReal a b) (densityCDF (uniformPDFReal a b)) m =
      b - (b - a) / ((m : ℝ) + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 := singleG_div_eq_singleH (uniformPDFReal a b)
    (densityCDF (uniformPDFReal a b)) le_rfl m
  rw [Nat.cast_one, div_one] at h1
  rw [← h1, singleG_uniformPDFReal_eq ha hab (by simpa using hm_pos)]
  simp

/-- Closed-form Lagrange-multiplier continuous sample-rate allocation for uniform distributions
`U[a_i, b_i]`:
`cHat_i = (√(b_i - a_i) / ((∑ j, √(b_j - a_j)) / M)) * (K / M + 1 / n) - 1 / n`. -/
noncomputable def uniformOptimalC {M : ℕ} (a b : Fin M → ℝ) (n K : ℕ) :
    EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 fun i ↦
    (√(b i - a i) / ((∑ j : Fin M, √(b j - a j)) / (M : ℝ))) *
      ((K : ℝ) / (M : ℝ) + 1 / (n : ℝ)) - 1 / (n : ℝ)

/-- Definitional unfolding of `uniformOptimalC`. -/
theorem uniformOptimalC_def {M : ℕ} (a b : Fin M → ℝ) (n K : ℕ) :
    uniformOptimalC a b n K =
      WithLp.toLp 2 fun i ↦
        (√(b i - a i) / ((∑ j : Fin M, √(b j - a j)) / (M : ℝ))) *
          ((K : ℝ) / (M : ℝ) + 1 / (n : ℝ)) - 1 / (n : ℝ) := by
  delta uniformOptimalC; rfl

/-- Coordinate evaluation of `uniformOptimalC`. -/
@[simp, grind =]
theorem uniformOptimalC_apply {M : ℕ} (a b : Fin M → ℝ) (n K : ℕ) (i : Fin M) :
    uniformOptimalC a b n K i =
      (√(b i - a i) / ((∑ j : Fin M, √(b j - a j)) / (M : ℝ))) *
        ((K : ℝ) / (M : ℝ) + 1 / (n : ℝ)) - 1 / (n : ℝ) := by
  delta uniformOptimalC; rfl

private theorem sum_sqrt_sub_pos {M : ℕ} (hM : 0 < M) {a b : Fin M → ℝ} (hab : ∀ i, a i < b i) :
    0 < ∑ j : Fin M, √(b j - a j) := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun j _ ↦ Real.sqrt_pos.mpr (sub_pos.mpr (hab j))) hne

/-- The coordinates of `uniformOptimalC a b n K` sum identically to `K` whenever `0 < M`, `1 ≤ n`,
and `a i < b i` for all `i`. -/
theorem sum_uniformOptimalC_eq {M : ℕ} (hM : 0 < M) {a b : Fin M → ℝ} (hab : ∀ i, a i < b i)
    {n : ℕ} (hn : 1 ≤ n) (K : ℕ) :
    ∑ i : Fin M, uniformOptimalC a b n K i = (K : ℝ) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hM)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hS_ne : (∑ j : Fin M, √(b j - a j)) ≠ 0 := (sum_sqrt_sub_pos hM hab).ne'
  simp only [uniformOptimalC_apply, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hM_ne, hn_ne, hS_ne]
  ring

/-- Variance-governed sampling rate monotonicity: if `b i - a i ≤ b j - a j` (equivalently,
`(b i - a i)^2 / 12 ≤ (b j - a j)^2 / 12` for `a ≤ b`), then
`uniformOptimalC a b n K i ≤ uniformOptimalC a b n K j`. -/
theorem uniformOptimalC_mono_span {M : ℕ} (hM : 0 < M) {a b : Fin M → ℝ} (hab : ∀ i, a i < b i)
    (n K : ℕ) {i j : Fin M} (hspan : b i - a i ≤ b j - a j) :
    uniformOptimalC a b n K i ≤ uniformOptimalC a b n K j := by
  have hden : 0 < (∑ k : Fin M, √(b k - a k)) / (M : ℝ) :=
    div_pos (sum_sqrt_sub_pos hM hab) (Nat.cast_pos.mpr hM)
  have hfac : 0 ≤ (K : ℝ) / (M : ℝ) + 1 / (n : ℝ) :=
    add_nonneg (div_nonneg (Nat.cast_nonneg K) (Nat.cast_nonneg M))
      (div_nonneg zero_le_one (Nat.cast_nonneg n))
  simp only [uniformOptimalC_apply]
  refine sub_le_sub_right (mul_le_mul_of_nonneg_right ?_ hfac) _
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hspan) hden.le

/-- Variance-governed sampling rate monotonicity expressed directly in terms of
`ProbabilityTheory.variance id (uniformMeasure (a i) (b i))`. -/
theorem uniformOptimalC_mono_variance {M : ℕ} (hM : 0 < M) {a b : Fin M → ℝ}
    (hab : ∀ i, a i < b i) (n K : ℕ) {i j : Fin M}
    (hvar : variance id (uniformMeasure (a i) (b i)) ≤
      variance id (uniformMeasure (a j) (b j))) :
    uniformOptimalC a b n K i ≤ uniformOptimalC a b n K j := by
  rw [variance_id_uniformMeasure (hab i), variance_id_uniformMeasure (hab j)] at hvar
  have hsq : (b i - a i) ^ 2 ≤ (b j - a j) ^ 2 := by linarith
  have hspan : b i - a i ≤ b j - a j :=
    (sq_le_sq₀ (sub_pos.mpr (hab i)).le (sub_pos.mpr (hab j)).le).mp hsq
  exact uniformOptimalC_mono_span hM hab n K hspan

private theorem uniform_concavity_tangent {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 1 ≤ n)
    {c cHat : ℝ} (hc : 0 ≤ c) (hcHat : 0 ≤ cHat) :
    b - (b - a) / (c * (n : ℝ) + 1) ≤
      b - (b - a) / (cHat * (n : ℝ) + 1) +
        ((n : ℝ) * (b - a)) / (cHat * (n : ℝ) + 1) ^ 2 * (c - cHat) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hu : 0 < c * (n : ℝ) + 1 := by nlinarith
  have huHat : 0 < cHat * (n : ℝ) + 1 := by nlinarith
  have hdiff :
      (b - (b - a) / (cHat * (n : ℝ) + 1) +
          ((n : ℝ) * (b - a)) / (cHat * (n : ℝ) + 1) ^ 2 * (c - cHat)) -
        (b - (b - a) / (c * (n : ℝ) + 1)) =
        ((b - a) * (n : ℝ) ^ 2 * (c - cHat) ^ 2) /
          ((c * (n : ℝ) + 1) * (cHat * (n : ℝ) + 1) ^ 2) := by
    field_simp [hu.ne', huHat.ne']
    ring
  have hnonneg :
      0 ≤ ((b - a) * (n : ℝ) ^ 2 * (c - cHat) ^ 2) /
        ((c * (n : ℝ) + 1) * (cHat * (n : ℝ) + 1) ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg hba.le (sq_nonneg _)) (sq_nonneg _))
      (mul_nonneg hu.le (sq_nonneg _))
  linarith

/-- Smooth surrogate objective `∑ i, (b_i - (b_i - a_i) / (c_i * n + 1))` agreeing with `objG`
on `{c | ∀ i, 0 < c i}` for uniform sequences `U[a_i, b_i]`. -/
noncomputable def uniformRelaxObj {M : ℕ} (a b : Fin M → ℝ) (n : ℕ)
    (c : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ∑ i : Fin M, (b i - (b i - a i) / (c i * (n : ℝ) + 1))

/-- Definitional unfolding of `uniformRelaxObj`. -/
theorem uniformRelaxObj_def {M : ℕ} (a b : Fin M → ℝ) (n : ℕ) (c : EuclideanSpace ℝ (Fin M)) :
    uniformRelaxObj a b n c = ∑ i : Fin M, (b i - (b i - a i) / (c i * (n : ℝ) + 1)) := by
  delta uniformRelaxObj; rfl

private theorem isMaxOn_uniformRelaxObj_uniformOptimalC {M : ℕ} (hM : 0 < M) {a b : Fin M → ℝ}
    (hab : ∀ i, a i < b i) {n : ℕ} (hn : 1 ≤ n) (K : ℕ)
    (hcHat_mem : uniformOptimalC a b n K ∈ domainD M (K : ℝ)) :
    IsMaxOn (uniformRelaxObj a b n) (domainD M (K : ℝ)) (uniformOptimalC a b n K) := by
  let cHat := uniformOptimalC a b n K
  let S := ∑ j : Fin M, √(b j - a j)
  have hS_pos : 0 < S := sum_sqrt_sub_pos hM hab
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hM)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hKM_pos : 0 < (K : ℝ) * (n : ℝ) + (M : ℝ) := by positivity
  have hslope : ∀ i : Fin M,
      ((n : ℝ) * (b i - a i)) / (cHat i * (n : ℝ) + 1) ^ 2 =
        ((n : ℝ) * S ^ 2) / ((K : ℝ) * (n : ℝ) + (M : ℝ)) ^ 2 := by
    intro i
    have hden_eq : cHat i * (n : ℝ) + 1 = √(b i - a i) * ((K : ℝ) * (n : ℝ) + (M : ℝ)) / S := by
      dsimp only [cHat, S]; rw [uniformOptimalC_apply]
      field_simp [hM_ne, hn_pos.ne', hS_pos.ne']; ring
    rw [hden_eq]
    field_simp [hS_pos.ne', hKM_pos.ne', (Real.sqrt_pos.mpr (sub_pos.mpr (hab i))).ne']
    rw [Real.sq_sqrt (sub_pos.mpr (hab i)).le]
  have hcHat_D := mem_domainD_iff.mp hcHat_mem
  intro c hc
  have hc_D := mem_domainD_iff.mp hc
  have hsum_zero : ∑ i : Fin M, (c i - cHat i) = 0 := by
    rw [Finset.sum_sub_distrib, hc_D.2, hcHat_D.2, sub_self]
  change uniformRelaxObj a b n c ≤ uniformRelaxObj a b n cHat
  rw [uniformRelaxObj_def, uniformRelaxObj_def]
  calc
    ∑ i : Fin M, (b i - (b i - a i) / (c i * (n : ℝ) + 1))
      ≤ ∑ i : Fin M, (b i - (b i - a i) / (cHat i * (n : ℝ) + 1) +
          ((n : ℝ) * (b i - a i)) / (cHat i * (n : ℝ) + 1) ^ 2 * (c i - cHat i)) :=
        Finset.sum_le_sum fun i _ ↦
          uniform_concavity_tangent (hab i) hn (hc_D.1 i).1 (hcHat_D.1 i).1
    _ = (∑ i : Fin M, (b i - (b i - a i) / (cHat i * (n : ℝ) + 1))) +
          (((n : ℝ) * S ^ 2) / ((K : ℝ) * (n : ℝ) + (M : ℝ)) ^ 2) *
            (∑ i : Fin M, (c i - cHat i)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [hslope i])
    _ = ∑ i : Fin M, (b i - (b i - a i) / (cHat i * (n : ℝ) + 1)) := by
        rw [hsum_zero, mul_zero, add_zero]

/-- Exact global optimality of `uniformOptimalC a b n K` on `domainD M K` for independent
`U[a_i, b_i]` sequences (`0 ≤ a_i < b_i`) whenever `uniformOptimalC a b n K` is feasible and
positive on coordinates with `a_i > 0`. -/
theorem isMaxOn_objG_uniformOptimalC {M : ℕ} (hM : 0 < M) {a b : Fin M → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i) {n : ℕ} (hn : 1 ≤ n) (K : ℕ)
    (hcHat_mem : uniformOptimalC a b n K ∈ domainD M (K : ℝ))
    (hcHat_pos : ∀ i, a i = 0 ∨ 0 < uniformOptimalC a b n K i) :
    IsMaxOn (objG (fun i ↦ uniformPDFReal (a i) (b i))
      (fun i ↦ densityCDF (uniformPDFReal (a i) (b i))) n)
      (domainD M (K : ℝ)) (uniformOptimalC a b n K) := by
  let cHat := uniformOptimalC a b n K
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcHat_D : (∀ i, 0 ≤ cHat i ∧ cHat i ≤ 1) ∧ ∑ i, cHat i = (K : ℝ) :=
    mem_domainD_iff.mp hcHat_mem
  have hobj_cHat :
      objG (fun i ↦ uniformPDFReal (a i) (b i))
          (fun i ↦ densityCDF (uniformPDFReal (a i) (b i))) n cHat =
        uniformRelaxObj a b n cHat := by
    rw [objG_eq_sum_singleG, uniformRelaxObj_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hcHat_pos i with hai | hci
    · rcases eq_or_lt_of_le (hcHat_D.1 i).1 with hceq | hclt
      · simp [← hceq, hai]
      · exact singleG_uniformPDFReal_eq (ha i) (hab i) (mul_pos hclt hn_pos)
    · exact singleG_uniformPDFReal_eq (ha i) (hab i) (mul_pos hci hn_pos)
  intro c hc
  have hc_D : (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ ∑ i, c i = (K : ℝ) := mem_domainD_iff.mp hc
  change objG (fun i ↦ uniformPDFReal (a i) (b i))
      (fun i ↦ densityCDF (uniformPDFReal (a i) (b i))) n c ≤
    objG (fun i ↦ uniformPDFReal (a i) (b i))
      (fun i ↦ densityCDF (uniformPDFReal (a i) (b i))) n cHat
  rw [hobj_cHat, objG_eq_sum_singleG]
  refine (Finset.sum_le_sum fun i _ ↦
    singleG_uniformPDFReal_le (ha i) (hab i) n (hc_D.1 i).1).trans ?_
  rw [← uniformRelaxObj_def]
  exact isMaxOn_uniformRelaxObj_uniformOptimalC hM hab hn K hcHat_mem hc

private theorem uniformRelaxObj_smooth_on {M n K : ℕ} (a b : Fin M → ℝ) :
    let U : Set (EuclideanSpace ℝ (Fin M)) := {c | ∀ i : Fin M, -1 < c i * (n : ℝ)}
    IsOpen U ∧ domainD M (K : ℝ) ⊆ U ∧ ContDiffOn ℝ 1 (uniformRelaxObj a b n) U := by
  intro U
  have hUopen : IsOpen U := by
    rw [show U = ⋂ i : Fin M,
      {c : EuclideanSpace ℝ (Fin M) | -1 < c i * (n : ℝ)} by ext c; simp [U]]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul continuous_const)
  have hDU : domainD M (K : ℝ) ⊆ U := fun c hc i ↦ by
    have h0 : 0 ≤ c i * (n : ℝ) := mul_nonneg ((mem_domainD_iff.mp hc).1 i).1 (Nat.cast_nonneg n)
    linarith
  have hcd : ContDiffOn ℝ 1 (uniformRelaxObj a b n) U := by
    refine ContDiffOn.sum fun i _ ↦ ?_
    let pr : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    have hlin : ContDiffOn ℝ 1 (fun x : EuclideanSpace ℝ (Fin M) ↦ pr x * (n : ℝ) + 1) U :=
      ((pr.contDiff.contDiffOn (s := U) (n := 1)).mul
        (contDiffOn_const (c := (n : ℝ)))).add (contDiffOn_const (c := (1 : ℝ)))
    exact (contDiffOn_const (c := b i)).sub
      ((contDiffOn_const (c := b i - a i)).div hlin fun x hx ↦ by have hi := hx i; linarith)
  exact ⟨hUopen, hDU, hcd⟩

private theorem uniformRelaxObj_smooth_props {M n K : ℕ} (a b : Fin M → ℝ) :
    (∀ c ∈ domainD M (K : ℝ), DifferentiableAt ℝ (uniformRelaxObj a b n) c) ∧
      BddAbove ((fun c ↦ ‖gradient (uniformRelaxObj a b n) c‖) '' domainD M (K : ℝ)) := by
  let U : Set (EuclideanSpace ℝ (Fin M)) := {c | ∀ i : Fin M, -1 < c i * (n : ℝ)}
  obtain ⟨hUopen, hDU, hcd⟩ := uniformRelaxObj_smooth_on (M := M) (n := n) (K := K) a b
  have hdiffD : ∀ c ∈ domainD M (K : ℝ), DifferentiableAt ℝ (uniformRelaxObj a b n) c :=
    fun c hc ↦ (hcd.differentiableOn one_ne_zero).differentiableAt (hUopen.mem_nhds (hDU hc))
  have hcontN : ContinuousOn (fun c ↦ ‖gradient (uniformRelaxObj a b n) c‖) U := by
    simpa only [norm_gradient_eq_norm_fderiv] using
      (hcd.continuousOn_fderiv_of_isOpen hUopen le_rfl).norm
  exact ⟨hdiffD, bddAbove_norm_gradient_of_continuousOn (hcontN.mono hDU)⟩

private theorem objG_smooth_of_eq_uniformRelaxObj {M n : ℕ} {a b : Fin M → ℝ}
    {f F : Fin M → ℝ → ℝ} {U S : Set (EuclideanSpace ℝ (Fin M))}
    (hUopen : IsOpen U) (hSU : S ⊆ U)
    (heqU : ∀ c ∈ U, objG f F n c = uniformRelaxObj a b n c)
    (hdiff_rel : ∀ c ∈ S, DifferentiableAt ℝ (uniformRelaxObj a b n) c)
    (hbdd_rel : BddAbove ((fun c ↦ ‖gradient (uniformRelaxObj a b n) c‖) '' S)) :
    (∀ c ∈ S, gradient (objG f F n) c = gradient (uniformRelaxObj a b n) c) ∧
    (∀ c ∈ S, DifferentiableAt ℝ (objG f F n) c) ∧
    BddAbove ((fun c ↦ ‖gradient (objG f F n) c‖) '' S) := by
  have hgrad : ∀ c ∈ S, gradient (objG f F n) c = gradient (uniformRelaxObj a b n) c :=
    fun c hc ↦ by
      have hev := Filter.eventuallyEq_of_mem (hUopen.mem_nhds (hSU hc)) heqU
      simp only [gradient, hev.fderiv_eq]
  have hdiff : ∀ c ∈ S, DifferentiableAt ℝ (objG f F n) c := fun c hc ↦
    (hdiff_rel c hc).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hUopen.mem_nhds (hSU hc)) heqU)
  refine ⟨hgrad, hdiff, hbdd_rel.mono ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨c, hc, congrArg norm (hgrad c hc).symm⟩

private theorem sqrt_two_bounds : (141 : ℝ) / 100 < √2 ∧ √2 < 142 / 100 :=
  ⟨(Real.sqrt_sq (by norm_num : (0 : ℝ) ≤
    141 / 100)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
   (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤
     142 / 100)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

private theorem singleG_zeroUniform_eq {B : ℝ} (hB : 0 < B) (n : ℕ) {r : ℝ}
    (hr : -1 < r * (n : ℝ)) :
    singleG (uniformPDFReal 0 B) (densityCDF (uniformPDFReal 0 B)) n r =
      B - (B - 0) / (r * (n : ℝ) + 1) := by
  rw [singleG_def]
  have hcongr :
      (fun x ↦ x * (densityCDF (uniformPDFReal 0 B) x) ^ (r * (n : ℝ) - 1) *
        uniformPDFReal 0 B x) =
        (Ioc (0 : ℝ) B).indicator (fun x ↦ (x / B) ^ (r * (n : ℝ))) := by
    ext x
    by_cases hx : x ∈ Ioc (0 : ℝ) B
    · rw [indicator_of_mem hx,
        densityCDF_uniformPDFReal_of_mem_Icc le_rfl hB (Ioc_subset_Icc_self hx),
        uniformPDFReal_of_mem hx, sub_zero, sub_zero]
      rw [show x * (x / B) ^ (r * (n : ℝ) - 1) * B⁻¹ =
          (x / B) ^ (1 : ℝ) * (x / B) ^ (r * (n : ℝ) - 1) by
        rw [Real.rpow_one, div_eq_mul_inv]; ring, ← Real.rpow_add (div_pos hx.1 hB) 1 _]
      ring_nf
    · rw [indicator_of_notMem hx, uniformPDFReal_of_notMem hx, mul_zero]
  rw [hcongr, setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr Ioc_subset_Ioi_self, ← intervalIntegral.integral_of_le hB.le]
  have hcomp : ∫ x in (0 : ℝ)..B, (x / B) ^ (r * (n : ℝ)) =
      B * ∫ u in (0 : ℝ)..1, u ^ (r * (n : ℝ)) := by
    have hinv := intervalIntegral.inv_mul_integral_comp_div
      (a := (0 : ℝ)) (b := B) (f := fun u : ℝ ↦ u ^ (r * (n : ℝ))) B
    rw [zero_div, div_self hB.ne'] at hinv
    rw [← hinv, ← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
  have hrpow : ∫ u in (0 : ℝ)..1, u ^ (r * (n : ℝ)) = 1 / (r * (n : ℝ) + 1) := by
    rw [integral_rpow (Or.inl hr), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]
  rw [hcomp, hrpow, sub_zero]
  field_simp [(by linarith : r * (n : ℝ) + 1 ≠ 0)]; ring

/-- Non-degenerate `M = 2, K = 1` witness for the global approximation-cost bound
`approxCost_le_maxGradNorm_mul_err` on the full continuous simplex `domainD 2 1` for zero-anchored
uniform distributions `U[0, 2]` and `U[0, 1]` and any horizon `n ≥ 1`. -/
theorem exists_zeroUniform_approxCost_bound {n : ℕ} (hn : 1 ≤ n) :
    let b : Fin 2 → ℝ := ![2, 1]
    let f : Fin 2 → ℝ → ℝ := fun i ↦ uniformPDFReal 0 (b i)
    let F : Fin 2 → ℝ → ℝ := fun i ↦ densityCDF (f i)
    (0 < b 0 ∧ 0 < b 1 ∧ b 0 ≠ b 1) ∧
    ((∀ c ∈ domainD 2 (1 : ℝ), DifferentiableAt ℝ (objG f F n) c) ∧
      BddAbove ((fun c ↦ ‖gradient (objG f F n) c‖) '' domainD 2 (1 : ℝ))) ∧
    (∃ (nStar : Fin 2 → ℕ) (cHat : EuclideanSpace ℝ (Fin 2)) (nCheck : Fin 2 → ℕ),
      nStar ∈ feasibleP1 2 n 1 ∧ IsMaxOn (objH f F) (feasibleP1 2 n 1) nStar ∧
      cHat ∈ domainD 2 (1 : ℝ) ∧ IsMaxOn (objG f F n) (domainD 2 (1 : ℝ)) cHat ∧
      nCheck ∈ feasibleP3 2 n 1 cHat ∧ IsMaxOn (objH f F) (feasibleP3 2 n 1 cHat) nCheck ∧
      approxCost f F nStar nCheck ≤
        maxGradNorm (objG f F n) (1 : ℝ) * roundingError n cHat nCheck) := by
  intro b f F
  let a : Fin 2 → ℝ := ![0, 0]
  have ha0 : ∀ i : Fin 2, 0 ≤ a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hb0 : ∀ i : Fin 2, 0 < b i := fun i ↦ by fin_cases i <;> norm_num [b]
  have hab : ∀ i : Fin 2, a i < b i := fun i ↦ by fin_cases i <;> norm_num [a, b]
  obtain ⟨hUopen, hDU_nat, _⟩ := uniformRelaxObj_smooth_on (M := 2) (n := n) (K := 1) 0 b
  obtain ⟨hdiff_rel, hbdd_rel⟩ := uniformRelaxObj_smooth_props (M := 2) (n := n) (K := 1) 0 b
  have heqU : ∀ c ∈ {c : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, -1 < c i * (n : ℝ)},
      objG f F n c = uniformRelaxObj 0 b n c := fun c hc ↦ by
    rw [objG_eq_sum_singleG, uniformRelaxObj_def]
    exact Finset.sum_congr rfl fun i _ ↦ singleG_zeroUniform_eq (hb0 i) n (hc i)
  obtain ⟨_, hdiff, hbdd⟩ := objG_smooth_of_eq_uniformRelaxObj hUopen
    (by simpa only [Nat.cast_one] using hDU_nat) heqU
    (by simpa only [Nat.cast_one] using hdiff_rel)
    (by simpa only [Nat.cast_one] using hbdd_rel)
  let cHat : EuclideanSpace ℝ (Fin 2) := uniformOptimalC a b n 1
  have hsum_cHat : ∑ i : Fin 2, cHat i = (1 : ℝ) := by
    simpa only [Nat.cast_one] using sum_uniformOptimalC_eq (by decide) hab hn 1
  have hcHat_pos : ∀ i : Fin 2, 0 < cHat i := by
    obtain ⟨h2_lo, h2_hi⟩ := sqrt_two_bounds
    let S : ℝ := ∑ j : Fin 2, √(b j - a j)
    have hS_ne : (∑ j : Fin 2, √(b j - a j)) ≠ 0 := (sum_sqrt_sub_pos (by decide) hab).ne'
    have hS_eq : S = √2 + 1 := by
      simp only [S, Fin.sum_univ_two, a, b, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
        Real.sqrt_one]
    have hS2_pos : 0 < √2 + 1 := by linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hcoord : ∀ i : Fin 2,
        cHat i = (√(b i - a i) * ((n : ℝ) + 2) - S) / (S * (n : ℝ)) := fun i ↦ by
      dsimp only [cHat, S]; rw [uniformOptimalC_apply]
      norm_num only [Nat.cast_ofNat, Nat.cast_one]; field_simp [hS_ne, hn_pos.ne']
    intro i; fin_cases i
    · change 0 < cHat 0; rw [hcoord 0, show √(b 0 - a 0) = √2 by norm_num [a, b], hS_eq]
      exact div_pos (by nlinarith) (mul_pos hS2_pos hn_pos)
    · change 0 < cHat 1; rw [hcoord 1, show √(b 1 - a 1) = 1 by norm_num [a, b], hS_eq]
      exact div_pos (by linarith) (mul_pos hS2_pos hn_pos)
  have hcHat_mem : cHat ∈ domainD 2 (1 : ℝ) := by
    refine mem_domainD_iff.mpr ⟨fun i ↦ ⟨(hcHat_pos i).le, ?_⟩, hsum_cHat⟩
    have h01 : cHat 0 + cHat 1 = 1 := by simpa only [Fin.sum_univ_two] using hsum_cHat
    fin_cases i
    · exact (lt_add_of_pos_right (cHat 0) (hcHat_pos 1)).le.trans_eq h01
    · exact (lt_add_of_pos_left (cHat 1) (hcHat_pos 0)).le.trans_eq h01
  have hcHat_max : IsMaxOn (objG f F n) (domainD 2 (1 : ℝ)) cHat := by
    have hf_eq : f = fun i ↦ uniformPDFReal (a i) (b i) := by ext i x; fin_cases i <;> rfl
    have hF_eq : F = fun i ↦ densityCDF (uniformPDFReal (a i) (b i)) := by simp only [F, hf_eq]
    rw [hf_eq, hF_eq]
    simpa only [Nat.cast_one] using isMaxOn_objG_uniformOptimalC (by decide) ha0 hab hn 1
      (by simpa only [Nat.cast_one] using hcHat_mem) (fun i ↦ Or.inr (hcHat_pos i))
  rcases exists_isMaxOn_feasibleP1 (objH f F) (by decide : 1 ≤ 2) with
    ⟨nStar, hnStar_mem, hnStar_max⟩
  rcases exists_isMaxOn_feasibleP3 (M := 2) (n := n) (K := 1) (objH f F)
      (by simpa only [Nat.cast_one] using hcHat_mem) with
    ⟨nCheck, hnCheck_mem, hnCheck_max⟩
  refine ⟨⟨hb0 0, hb0 1, by norm_num [b]⟩, ⟨hdiff, hbdd⟩,
    nStar, cHat, nCheck, hnStar_mem, hnStar_max, hcHat_mem, hcHat_max,
    by simpa only [Nat.cast_one] using hnCheck_mem,
    by simpa only [Nat.cast_one] using hnCheck_max, ?_⟩
  simpa only [Nat.cast_one] using approxCost_le_maxGradNorm_mul_err f F hn hnStar_mem hnStar_max
    (by simpa only [Nat.cast_one] using hcHat_mem) (by simpa only [Nat.cast_one] using hcHat_max)
    (by simpa only [Nat.cast_one] using hnCheck_mem) (by simpa only [Nat.cast_one] using hdiff)
    (by simpa only [Nat.cast_one] using hbdd)

/-! ### 2. Gaussian Densities Example (Blom Approximation) -/

/-- Reduced Blom-approximated objective `∑ i, σ_i / (c_i * n + 1 / 4)` for Gaussian sequences
`N(μ_i, σ_i^2)`. -/
noncomputable def gaussianApproxObj {M : ℕ} (σ : Fin M → ℝ) (n : ℕ)
    (c : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ∑ i : Fin M, σ i / (c i * (n : ℝ) + 1 / 4)

/-- Definitional unfolding of `gaussianApproxObj`. -/
theorem gaussianApproxObj_def {M : ℕ} (σ : Fin M → ℝ) (n : ℕ) (c : EuclideanSpace ℝ (Fin M)) :
    gaussianApproxObj σ n c = ∑ i : Fin M, σ i / (c i * (n : ℝ) + 1 / 4) := by
  delta gaussianApproxObj; rfl

/-- Full Blom asymptotic objective
`∑ i, (μ_i + σ_i * √(π / 2) * (10 / 8) * (1 / (c_i * n + 1 / 4) - 4 / 5))`. -/
noncomputable def gaussianBlomObj {M : ℕ} (μ σ : Fin M → ℝ) (n : ℕ)
    (c : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ∑ i : Fin M,
    (μ i + σ i * √(Real.pi / 2) * (10 / 8) * (1 / (c i * (n : ℝ) + 1 / 4) - 4 / 5))

/-- Definitional unfolding of `gaussianBlomObj`. -/
theorem gaussianBlomObj_def {M : ℕ} (μ σ : Fin M → ℝ) (n : ℕ) (c : EuclideanSpace ℝ (Fin M)) :
    gaussianBlomObj μ σ n c =
      ∑ i : Fin M,
        (μ i + σ i * √(Real.pi / 2) * (10 / 8) * (1 / (c i * (n : ℝ) + 1 / 4) - 4 / 5)) := by
  delta gaussianBlomObj; rfl

/-- Exact affine relation between `gaussianBlomObj` and `gaussianApproxObj`. -/
theorem gaussianBlomObj_eq_add_mul_gaussianApproxObj {M : ℕ} (μ σ : Fin M → ℝ) (n : ℕ)
    (c : EuclideanSpace ℝ (Fin M)) :
    gaussianBlomObj μ σ n c =
      (∑ i : Fin M, (μ i - σ i * √(Real.pi / 2) * (10 / 8) * (4 / 5))) +
        √(Real.pi / 2) * (10 / 8) * gaussianApproxObj σ n c := by
  rw [gaussianBlomObj_def, gaussianApproxObj_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  ring

/-- Repaired closed-form Lagrange-multiplier allocation for Gaussian sequences:
`cHat_i = (√(σ_i) / ((∑ j, √(σ_j)) / M)) * (K / M + (1 / 4) / n) - (1 / 4) / n`. -/
noncomputable def gaussianOptimalC {M : ℕ} (σ : Fin M → ℝ) (n K : ℕ) :
    EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 fun i ↦
    (√(σ i) / ((∑ j : Fin M, √(σ j)) / (M : ℝ))) *
      ((K : ℝ) / (M : ℝ) + (1 / 4 : ℝ) / (n : ℝ)) - (1 / 4 : ℝ) / (n : ℝ)

/-- Definitional unfolding of `gaussianOptimalC`. -/
theorem gaussianOptimalC_def {M : ℕ} (σ : Fin M → ℝ) (n K : ℕ) :
    gaussianOptimalC σ n K =
      WithLp.toLp 2 fun i ↦
        (√(σ i) / ((∑ j : Fin M, √(σ j)) / (M : ℝ))) *
          ((K : ℝ) / (M : ℝ) + (1 / 4 : ℝ) / (n : ℝ)) - (1 / 4 : ℝ) / (n : ℝ) := by
  delta gaussianOptimalC; rfl

/-- Coordinate evaluation of `gaussianOptimalC`. -/
@[simp, grind =]
theorem gaussianOptimalC_apply {M : ℕ} (σ : Fin M → ℝ) (n K : ℕ) (i : Fin M) :
    gaussianOptimalC σ n K i =
      (√(σ i) / ((∑ j : Fin M, √(σ j)) / (M : ℝ))) *
        ((K : ℝ) / (M : ℝ) + (1 / 4 : ℝ) / (n : ℝ)) - (1 / 4 : ℝ) / (n : ℝ) := by
  delta gaussianOptimalC; rfl

private theorem sum_sqrt_pos {M : ℕ} (hM : 0 < M) {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) :
    0 < ∑ j : Fin M, √(σ j) := by
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun j _ ↦ Real.sqrt_pos.mpr (hσ j)) hne

/-- The coordinates of `gaussianOptimalC σ n K` sum identically to `K` whenever `0 < M`, `1 ≤ n`,
and `0 < σ i` for all `i`. -/
theorem sum_gaussianOptimalC_eq {M : ℕ} (hM : 0 < M) {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i)
    {n : ℕ} (hn : 1 ≤ n) (K : ℕ) :
    ∑ i : Fin M, gaussianOptimalC σ n K i = (K : ℝ) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hM)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hS_ne : (∑ j : Fin M, √(σ j)) ≠ 0 := (sum_sqrt_pos hM hσ).ne'
  simp only [gaussianOptimalC_apply, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hM_ne, hn_ne, hS_ne]
  ring

/-- Monotonicity of `gaussianOptimalC` with respect to standard deviation `σ_i` (and variance
`σ_i^2`). -/
theorem gaussianOptimalC_mono_sigma {M : ℕ} (hM : 0 < M) {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i)
    (n K : ℕ) {i j : Fin M} (hij : σ i ≤ σ j) :
    gaussianOptimalC σ n K i ≤ gaussianOptimalC σ n K j := by
  have hden : 0 < (∑ k : Fin M, √(σ k)) / (M : ℝ) :=
    div_pos (sum_sqrt_pos hM hσ) (Nat.cast_pos.mpr hM)
  have hfac : 0 ≤ (K : ℝ) / (M : ℝ) + (1 / 4 : ℝ) / (n : ℝ) :=
    add_nonneg (div_nonneg (Nat.cast_nonneg K) (Nat.cast_nonneg M))
      (div_nonneg (by norm_num) (Nat.cast_nonneg n))
  simp only [gaussianOptimalC_apply]
  refine sub_le_sub_right (mul_le_mul_of_nonneg_right ?_ hfac) _
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hij) hden.le

/-- Variance-governed sampling rate monotonicity for Gaussian sequences `N(μ_i, σ_i^2)`
expressed directly in terms of `ProbabilityTheory.variance id (gaussianReal (μ i) ⟨σ i ^ 2, _⟩)`
(`multi_prophet.tex:419`). -/
theorem gaussianOptimalC_mono_variance {M : ℕ} (hM : 0 < M) (μ : Fin M → ℝ) {σ : Fin M → ℝ}
    (hσ : ∀ i, 0 < σ i) (n K : ℕ) {i j : Fin M}
    (hvar : variance id (gaussianReal (μ i) ⟨σ i ^ 2, sq_nonneg (σ i)⟩) ≤
      variance id (gaussianReal (μ j) ⟨σ j ^ 2, sq_nonneg (σ j)⟩)) :
    gaussianOptimalC σ n K i ≤ gaussianOptimalC σ n K j := by
  have hi : variance id (gaussianReal (μ i) ⟨σ i ^ 2, sq_nonneg (σ i)⟩) = σ i ^ 2 :=
    variance_id_gaussianReal
  have hj : variance id (gaussianReal (μ j) ⟨σ j ^ 2, sq_nonneg (σ j)⟩) = σ j ^ 2 :=
    variance_id_gaussianReal
  rw [hi, hj] at hvar
  exact gaussianOptimalC_mono_sigma hM hσ n K ((sq_le_sq₀ (hσ i).le (hσ j).le).mp hvar)

private theorem gaussian_convexity_tangent {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 1 ≤ n)
    {c cHat : ℝ} (hc : 0 ≤ c) (hcHat : 0 ≤ cHat) :
    s / (cHat * (n : ℝ) + 1 / 4) -
        ((n : ℝ) * s) / (cHat * (n : ℝ) + 1 / 4) ^ 2 * (c - cHat) ≤
      s / (c * (n : ℝ) + 1 / 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hu : 0 < c * (n : ℝ) + 1 / 4 := by nlinarith
  have huHat : 0 < cHat * (n : ℝ) + 1 / 4 := by nlinarith
  have hdiff :
      s / (c * (n : ℝ) + 1 / 4) -
        (s / (cHat * (n : ℝ) + 1 / 4) -
          ((n : ℝ) * s) / (cHat * (n : ℝ) + 1 / 4) ^ 2 * (c - cHat)) =
        (s * (n : ℝ) ^ 2 * (c - cHat) ^ 2) /
          ((c * (n : ℝ) + 1 / 4) * (cHat * (n : ℝ) + 1 / 4) ^ 2) := by
    field_simp [hu.ne', huHat.ne']
    ring
  have hnonneg :
      0 ≤ (s * (n : ℝ) ^ 2 * (c - cHat) ^ 2) /
        ((c * (n : ℝ) + 1 / 4) * (cHat * (n : ℝ) + 1 / 4) ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg hs.le (sq_nonneg _)) (sq_nonneg _))
      (mul_nonneg hu.le (sq_nonneg _))
  linarith

/-- Exact global optimality of `gaussianOptimalC σ n K` on `domainD M K` for `gaussianApproxObj σ n`
whenever `gaussianOptimalC σ n K ∈ domainD M K`. -/
theorem isMinOn_gaussianApproxObj_gaussianOptimalC {M : ℕ} (hM : 0 < M) {σ : Fin M → ℝ}
    (hσ : ∀ i, 0 < σ i) {n : ℕ} (hn : 1 ≤ n) (K : ℕ)
    (hcHat_mem : gaussianOptimalC σ n K ∈ domainD M (K : ℝ)) :
    IsMinOn (gaussianApproxObj σ n) (domainD M (K : ℝ)) (gaussianOptimalC σ n K) := by
  let cHat := gaussianOptimalC σ n K
  let S := ∑ j : Fin M, √(σ j)
  have hS_pos : 0 < S := sum_sqrt_pos hM hσ
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hM)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hKM_pos : 0 < (K : ℝ) * (n : ℝ) + (M : ℝ) / 4 := by positivity
  have hslope : ∀ i : Fin M,
      ((n : ℝ) * σ i) / (cHat i * (n : ℝ) + 1 / 4) ^ 2 =
        ((n : ℝ) * S ^ 2) / ((K : ℝ) * (n : ℝ) + (M : ℝ) / 4) ^ 2 := by
    intro i
    have hden_eq :
        cHat i * (n : ℝ) + 1 / 4 = √(σ i) * ((K : ℝ) * (n : ℝ) + (M : ℝ) / 4) / S := by
      dsimp only [cHat, S]; rw [gaussianOptimalC_apply]
      field_simp [hM_ne, hn_pos.ne', hS_pos.ne']; ring
    rw [hden_eq]
    field_simp [hS_pos.ne', hKM_pos.ne', (Real.sqrt_pos.mpr (hσ i)).ne']
    rw [Real.sq_sqrt (hσ i).le]
  have hcHat_D := mem_domainD_iff.mp hcHat_mem
  intro c hc
  have hc_D := mem_domainD_iff.mp hc
  change gaussianApproxObj σ n cHat ≤ gaussianApproxObj σ n c
  rw [gaussianApproxObj_def, gaussianApproxObj_def]
  calc
    ∑ i : Fin M, σ i / (cHat i * (n : ℝ) + 1 / 4)
      = (∑ i : Fin M, σ i / (cHat i * (n : ℝ) + 1 / 4)) -
          (((n : ℝ) * S ^ 2) / ((K : ℝ) * (n : ℝ) + (M : ℝ) / 4) ^ 2) *
            (∑ i : Fin M, (c i - cHat i)) := by
        rw [Finset.sum_sub_distrib, hc_D.2, hcHat_D.2, sub_self, mul_zero, sub_zero]
    _ = ∑ i : Fin M, (σ i / (cHat i * (n : ℝ) + 1 / 4) -
          ((n : ℝ) * σ i) / (cHat i * (n : ℝ) + 1 / 4) ^ 2 * (c i - cHat i)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hslope i]
    _ ≤ ∑ i : Fin M, σ i / (c i * (n : ℝ) + 1 / 4) :=
        Finset.sum_le_sum fun i _ ↦
          gaussian_convexity_tangent (hσ i) hn (hc_D.1 i).1 (hcHat_D.1 i).1

/-- Exact global optimality of `gaussianOptimalC σ n K` on `domainD M K` for the full Blom
objective `gaussianBlomObj μ σ n`. -/
theorem isMinOn_gaussianBlomObj_gaussianOptimalC {M : ℕ} (hM : 0 < M) (μ : Fin M → ℝ)
    {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) {n : ℕ} (hn : 1 ≤ n) (K : ℕ)
    (hcHat_mem : gaussianOptimalC σ n K ∈ domainD M (K : ℝ)) :
    IsMinOn (gaussianBlomObj μ σ n) (domainD M (K : ℝ)) (gaussianOptimalC σ n K) := by
  intro c hc
  change gaussianBlomObj μ σ n (gaussianOptimalC σ n K) ≤ gaussianBlomObj μ σ n c
  rw [gaussianBlomObj_eq_add_mul_gaussianApproxObj, gaussianBlomObj_eq_add_mul_gaussianApproxObj]
  have hfac : 0 ≤ √(Real.pi / 2) * (10 / 8) :=
    mul_nonneg (Real.sqrt_nonneg _) (by norm_num)
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (isMinOn_gaussianApproxObj_gaussianOptimalC hM hσ hn K hcHat_mem hc)
      hfac) _

/-- Non-degenerate distinct-variance witness (`σ = [4, 1]`, `M = 2`, `n = 1`, `K = 1`) for the
repaired Gaussian Lagrange allocation `gaussianOptimalC`. -/
theorem exists_gaussianOptimalC_distinct_witness (μ : Fin 2 → ℝ) :
    let σ : Fin 2 → ℝ := ![4, 1]
    (∀ i, 0 < σ i) ∧ σ 0 ≠ σ 1 ∧
    gaussianOptimalC σ 1 1 ∈ domainD 2 (1 : ℝ) ∧
    IsMinOn (gaussianApproxObj σ 1) (domainD 2 (1 : ℝ)) (gaussianOptimalC σ 1 1) ∧
    IsMinOn (gaussianBlomObj μ σ 1) (domainD 2 (1 : ℝ)) (gaussianOptimalC σ 1 1) := by
  intro σ
  have hσ_pos : ∀ i : Fin 2, 0 < σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  have hσ_ne : σ 0 ≠ σ 1 := by norm_num [σ]
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsum_sqrt : (∑ j : Fin 2, √(σ j)) = 3 := by
    simp only [Fin.sum_univ_two, σ, Matrix.cons_val_zero, Matrix.cons_val_one, h4, Real.sqrt_one]
    norm_num
  have hc0 : gaussianOptimalC σ 1 1 0 = 3 / 4 := by
    simp only [gaussianOptimalC_apply, hsum_sqrt, σ, Matrix.cons_val_zero, h4]; norm_num
  have hc1 : gaussianOptimalC σ 1 1 1 = 1 / 4 := by
    simp only [gaussianOptimalC_apply, hsum_sqrt, σ, Matrix.cons_val_one]; norm_num
  have hmem : gaussianOptimalC σ 1 1 ∈ domainD 2 (1 : ℝ) := by
    rw [mem_domainD_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · have hi0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
        rw [hi0, hc0]; norm_num
      · have hi1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
        rw [hi1, hc1]; norm_num
    · rw [Fin.sum_univ_two, hc0, hc1]; norm_num
  have hmem_nat : gaussianOptimalC σ 1 1 ∈ domainD 2 ((1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_one] using hmem
  exact ⟨hσ_pos, hσ_ne, hmem,
    by simpa only [Nat.cast_one] using
      isMinOn_gaussianApproxObj_gaussianOptimalC (by decide) hσ_pos le_rfl 1 hmem_nat,
    by simpa only [Nat.cast_one] using
      isMinOn_gaussianBlomObj_gaussianOptimalC (by decide) μ hσ_pos le_rfl 1 hmem_nat⟩

/-! ### 3. Three-Sequence Uniform Benchmark Instantiation -/

/-- Left endpoints `[0, 1 / 2, 1]` for the three-sequence uniform benchmark `U[0, 3]`,
`U[0.5, 2.5]`, `U[1, 2]`. -/
noncomputable def benchmarkUniformA : Fin 3 → ℝ :=
  ![0, 1 / 2, 1]

/-- Right endpoints `[3, 5 / 2, 2]` for the three-sequence uniform benchmark `U[0, 3]`,
`U[0.5, 2.5]`, `U[1, 2]`. -/
noncomputable def benchmarkUniformB : Fin 3 → ℝ :=
  ![3, 5 / 2, 2]

@[simp, grind =]
theorem benchmarkUniformA_zero : benchmarkUniformA 0 = 0 := by delta benchmarkUniformA; rfl

@[simp, grind =]
theorem benchmarkUniformA_one : benchmarkUniformA 1 = 1 / 2 := by delta benchmarkUniformA; rfl

@[simp, grind =]
theorem benchmarkUniformA_two : benchmarkUniformA 2 = 1 := by delta benchmarkUniformA; rfl

@[simp, grind =]
theorem benchmarkUniformB_zero : benchmarkUniformB 0 = 3 := by delta benchmarkUniformB; rfl

@[simp, grind =]
theorem benchmarkUniformB_one : benchmarkUniformB 1 = 5 / 2 := by delta benchmarkUniformB; rfl

@[simp, grind =]
theorem benchmarkUniformB_two : benchmarkUniformB 2 = 2 := by delta benchmarkUniformB; rfl

private theorem benchmarkUniformA_nonneg (i : Fin 3) : 0 ≤ benchmarkUniformA i := by
  fin_cases i <;> norm_num

private theorem benchmarkUniformA_lt_B (i : Fin 3) : benchmarkUniformA i < benchmarkUniformB i := by
  fin_cases i <;> norm_num

/-- All three benchmark uniform distributions have identical expected value `3 / 2` under
`TauCeti.Probability.uniformMeasure`. -/
theorem benchmarkUniform_mean_eq_integral (i : Fin 3) :
    ∫ x, x ∂uniformMeasure (benchmarkUniformA i) (benchmarkUniformB i) = 3 / 2 := by
  rw [integral_id_uniformMeasure (benchmarkUniformA_lt_B i)]
  fin_cases i <;> norm_num

/-- Coordinate spans `b_i - a_i` for the three benchmark uniform distributions equal `3, 2, 1`. -/
theorem benchmarkUniform_span_eq :
    benchmarkUniformB 0 - benchmarkUniformA 0 = 3 ∧
      benchmarkUniformB 1 - benchmarkUniformA 1 = 2 ∧
      benchmarkUniformB 2 - benchmarkUniformA 2 = 1 := by
  norm_num

/-- The three benchmark uniform distributions have strictly decreasing variances
`3 / 4 > 1 / 3 > 1 / 12` under `TauCeti.Probability.uniformMeasure`. -/
theorem benchmarkUniform_variance_strictAnti :
    StrictAnti (fun i : Fin 3 ↦
      variance id (uniformMeasure (benchmarkUniformA i) (benchmarkUniformB i))) := by
  have hvar : ∀ i : Fin 3,
      variance id (uniformMeasure (benchmarkUniformA i) (benchmarkUniformB i)) =
        (benchmarkUniformB i - benchmarkUniformA i) ^ 2 / 12 :=
    fun i ↦ variance_id_uniformMeasure (benchmarkUniformA_lt_B i)
  simp_rw [hvar]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

private theorem sqrt_three_bounds : (173 : ℝ) / 100 < √3 ∧ √3 < 174 / 100 :=
  ⟨(Real.sqrt_sq (by norm_num : (0 : ℝ) ≤
    173 / 100)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
   (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤
     174 / 100)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

private theorem benchmarkUniform_sum_sqrt_bounds :
    let S := ∑ j : Fin 3, √(benchmarkUniformB j - benchmarkUniformA j)
    (414 : ℝ) / 100 < S ∧ S < 416 / 100 := by
  have hsum_eq : (∑ j : Fin 3, √(benchmarkUniformB j - benchmarkUniformA j)) = √3 + √2 + 1 := by
    rw [Fin.sum_univ_three]; norm_num [add_assoc]
  obtain ⟨h3_lo, h3_hi⟩ := sqrt_three_bounds
  obtain ⟨h2_lo, h2_hi⟩ := sqrt_two_bounds
  dsimp only; rw [hsum_eq]; exact ⟨by linarith, by linarith⟩

private theorem benchmarkUniform_weight_bounds (i : Fin 3) :
    1 ≤ √(benchmarkUniformB i - benchmarkUniformA i) ∧
      √(benchmarkUniformB i - benchmarkUniformA i) < 174 / 100 := by
  obtain ⟨_, h3_hi⟩ := sqrt_three_bounds
  obtain ⟨_, h2_hi⟩ := sqrt_two_bounds
  fin_cases i
  · change 1 ≤ √(benchmarkUniformB 0 - benchmarkUniformA 0) ∧
      √(benchmarkUniformB 0 - benchmarkUniformA 0) < 174 / 100
    rw [show benchmarkUniformB 0 - benchmarkUniformA 0 = 3 by norm_num]; exact ⟨by linarith, h3_hi⟩
  · change 1 ≤ √(benchmarkUniformB 1 - benchmarkUniformA 1) ∧
      √(benchmarkUniformB 1 - benchmarkUniformA 1) < 174 / 100
    rw [show benchmarkUniformB 1 - benchmarkUniformA 1 =
      2 by norm_num]; exact ⟨by linarith, by linarith⟩
  · change 1 ≤ √(benchmarkUniformB 2 - benchmarkUniformA 2) ∧
      √(benchmarkUniformB 2 - benchmarkUniformA 2) < 174 / 100
    rw [show benchmarkUniformB 2 - benchmarkUniformA 2 = 1 by norm_num]; norm_num

private theorem uniformOptimalC_benchmarkUniform_coord {n K : ℕ} (hn : 1 ≤ n)
    (hK : K ∈ ({1, 2} : Finset ℕ)) (i : Fin 3) :
    let S : ℝ := ∑ j : Fin 3, √(benchmarkUniformB j - benchmarkUniformA j)
    let w : ℝ := √(benchmarkUniformB i - benchmarkUniformA i)
    0 < S ∧ ((K : ℝ) = 1 ∨ (K : ℝ) = 2) ∧ 1 ≤ w ∧ w < 174 / 100 ∧
      (414 : ℝ) / 100 < S ∧ S < 416 / 100 ∧
      uniformOptimalC benchmarkUniformA benchmarkUniformB n K i =
        (w * ((K : ℝ) * (n : ℝ) + 3) - S) / (S * (n : ℝ)) := by
  intro S w
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hK_cases : (K : ℝ) = 1 ∨ (K : ℝ) = 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl <;> norm_num
  obtain ⟨hS_lo, hS_hi⟩ := benchmarkUniform_sum_sqrt_bounds
  have hS_pos : 0 < S := by linarith
  obtain ⟨hw_lo, hw_hi⟩ := benchmarkUniform_weight_bounds i
  refine ⟨hS_pos, hK_cases, hw_lo, hw_hi, hS_lo, hS_hi, ?_⟩
  rw [uniformOptimalC_apply]
  change w / (S / 3) * ((K : ℝ) / 3 + 1 / (n : ℝ)) - 1 / (n : ℝ) = _
  field_simp [hS_pos.ne', hn_pos.ne']

/-- Every coordinate of `uniformOptimalC benchmarkUniformA benchmarkUniformB n K` lies strictly in
`(0, 1)` for all `n ∈ [5, 10]` and `K ∈ {1, 2}`. -/
theorem uniformOptimalC_benchmarkUniform_mem_Ioo {n K : ℕ} (hn : n ∈ Set.Icc 5 10)
    (hK : K ∈ ({1, 2} : Finset ℕ)) (i : Fin 3) :
    0 < uniformOptimalC benchmarkUniformA benchmarkUniformB n K i ∧
      uniformOptimalC benchmarkUniformA benchmarkUniformB n K i < 1 := by
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  obtain ⟨hS_pos, hK_cases, hw_lo, hw_hi, hS_lo, hS_hi, hcoord⟩ :=
    uniformOptimalC_benchmarkUniform_coord (le_trans (by decide) hn.1) hK i
  rw [hcoord]
  refine ⟨div_pos ?_ (mul_pos hS_pos hn_pos), (div_lt_one (mul_pos hS_pos hn_pos)).mpr ?_⟩
  · rcases hK_cases with hK1 | hK2 <;> [rw [hK1]; rw [hK2]] <;> nlinarith
  · rcases hK_cases with hK1 | hK2 <;> [rw [hK1]; rw [hK2]] <;> nlinarith

/-- Interior feasibility of `uniformOptimalC benchmarkUniformA benchmarkUniformB n K` in
`domainD 3 K` for every `n ∈ [5, 10]` and `K ∈ {1, 2}`. -/
theorem uniformOptimalC_benchmarkUniform_mem_domainD {n K : ℕ} (hn : n ∈ Set.Icc 5 10)
    (hK : K ∈ ({1, 2} : Finset ℕ)) :
    uniformOptimalC benchmarkUniformA benchmarkUniformB n K ∈ domainD 3 (K : ℝ) := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn.1
  rw [mem_domainD_iff]
  refine ⟨fun i ↦ ?_, sum_uniformOptimalC_eq (by decide) benchmarkUniformA_lt_B hn1 K⟩
  have hioo := uniformOptimalC_benchmarkUniform_mem_Ioo hn hK i
  exact ⟨hioo.1.le, hioo.2.le⟩

/-- Densities for the three benchmark uniform distributions `U[0, 3]`, `U[0.5, 2.5]`, `U[1, 2]`
using `TauCeti.Probability.uniformPDFReal`. -/
noncomputable def benchmarkUniformF : Fin 3 → ℝ → ℝ :=
  fun i ↦ uniformPDFReal (benchmarkUniformA i) (benchmarkUniformB i)

/-- Cumulative distribution functions for the three benchmark uniform distributions. -/
noncomputable def benchmarkUniformCDF : Fin 3 → ℝ → ℝ :=
  fun i ↦ densityCDF (benchmarkUniformF i)

/-- Exact global optimality of `uniformOptimalC benchmarkUniformA benchmarkUniformB n K` for the
three-sequence uniform benchmark objective `objG` on `domainD 3 K`. -/
theorem isMaxOn_objG_benchmarkUniform {n K : ℕ} (hn : n ∈ Set.Icc 5 10)
    (hK : K ∈ ({1, 2} : Finset ℕ)) :
    IsMaxOn (objG benchmarkUniformF benchmarkUniformCDF n) (domainD 3 (K : ℝ))
      (uniformOptimalC benchmarkUniformA benchmarkUniformB n K) := by
  have hn1 : 1 ≤ n := le_trans (by decide) hn.1
  exact isMaxOn_objG_uniformOptimalC (by decide) benchmarkUniformA_nonneg
    benchmarkUniformA_lt_B hn1 K (uniformOptimalC_benchmarkUniform_mem_domainD hn hK)
    (fun i ↦ Or.inr (uniformOptimalC_benchmarkUniform_mem_Ioo hn hK i).1)

private theorem integrable_max_zero_uniformMeasure (a b : ℝ) :
    Integrable (fun x : ℝ ↦ max 0 x) (uniformMeasure a b) := by
  refine integrable_uniformMeasure ?_
  have hcont : Continuous (fun x : ℝ ↦ max 0 x) := continuous_const.max continuous_id
  exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- Canonical product-space `IsMultiSeqModel` realization of the three-sequence uniform benchmark
`U[0, 3]`, `U[0.5, 2.5]`, `U[1, 2]` for any horizon `n : ℕ` using
`TauCeti.Probability.uniformMeasure`. -/
theorem isMultiSeqModel_benchmarkUniform (n : ℕ) :
    IsMultiSeqModel
      (productMultiSeq (M := 3) (n := n) (α := fun _ ↦ ℝ) (fun _ x ↦ max 0 x))
      (productMultiSeqMeasure (M := 3) (n := n) (α := fun _ ↦ ℝ)
        (fun i ↦ uniformMeasure (benchmarkUniformA i) (benchmarkUniformB i))) := by
  have hprob : ∀ i : Fin 3,
      IsProbabilityMeasure (uniformMeasure (benchmarkUniformA i) (benchmarkUniformB i)) :=
    fun i ↦ isProbabilityMeasure_uniformMeasure (benchmarkUniformA_lt_B i)
  exact isMultiSeqModel_productMultiSeq
    (fun i ↦ uniformMeasure (benchmarkUniformA i) (benchmarkUniformB i))
    (fun _ x ↦ le_max_left 0 x)
    (fun _ ↦ measurable_const.max measurable_id)
    (fun i ↦ integrable_max_zero_uniformMeasure (benchmarkUniformA i) (benchmarkUniformB i))

private lemma benchmarkUniform_budget_bounds {n K : ℕ} (hn : n ∈ Set.Icc 5 10)
    (hK : K ∈ ({1, 2} : Finset ℕ)) : K ≤ 3 ∧ 3 ≤ K * n := by
  have hn5 : 5 ≤ n := hn.1
  have hK_cases : K = 1 ∨ K = 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hK
    exact hK
  exact ⟨by rcases hK_cases with rfl | rfl <;> omega,
    by rcases hK_cases with rfl | rfl <;> omega⟩

/-- Existence of admissible joint policies on the canonical three-sequence uniform benchmark for
every `n ∈ [5, 10]` and `K ∈ {1, 2}`. -/
theorem exists_isAdmissiblePolicy_benchmarkUniform {n K : ℕ} (hn : n ∈ Set.Icc 5 10)
    (hK : K ∈ ({1, 2} : Finset ℕ)) :
    ∃ R T, IsAdmissiblePolicy
      (productMultiSeq (M := 3) (n := n) (α := fun _ ↦ ℝ) (fun _ x ↦ max 0 x)) R T K := by
  obtain ⟨hKM, hMKn⟩ := benchmarkUniform_budget_bounds hn hK
  exact exists_isAdmissiblePolicy _ hKM hMKn

/-- Every `TauCeti.Probability.uniformMeasure a b` assigns zero mass to singletons. -/
theorem nullSingletonClass_uniformMeasure {a b : ℝ} :
    NullSingletonClass (uniformMeasure a b) := by
  refine ⟨fun x ↦ ?_⟩
  rw [uniformMeasure_eq_withDensity, withDensity_apply _ (measurableSet_singleton x)]
  simp

/-- Each marginal distribution of the three-sequence uniform benchmark model coincides with
`TauCeti.Probability.uniformMeasure (benchmarkUniformA i) (benchmarkUniformB i)`. -/
theorem map_benchmarkUniform_eq_uniformMeasure (n : ℕ) (i : Fin 3) (m : Fin n) :
    (productMultiSeqMeasure (M := 3) (n := n) (α := fun _ ↦ ℝ)
      (fun k ↦ uniformMeasure (benchmarkUniformA k) (benchmarkUniformB k))).map
        (productMultiSeq (M := 3) (n := n) (α := fun _ ↦ ℝ) (fun _ x ↦ max 0 x) i m) =
      uniformMeasure (benchmarkUniformA i) (benchmarkUniformB i) := by
  let ν : Fin 3 → Measure ℝ :=
    fun k ↦ uniformMeasure (benchmarkUniformA k) (benchmarkUniformB k)
  have hprob : ∀ k : Fin 3, IsProbabilityMeasure (ν k) :=
    fun k ↦ isProbabilityMeasure_uniformMeasure (benchmarkUniformA_lt_B k)
  have hmp := MeasureTheory.measurePreserving_eval (fun p : Fin 3 × Fin n ↦ ν p.1) (i, m)
  have hcomp : productMultiSeq (M := 3) (n := n) (α := fun _ ↦ ℝ) (fun _ x ↦ max 0 x) i m =
      (fun x : ℝ ↦ max 0 x) ∘ Function.eval (i, m) := rfl
  have hmax_meas : Measurable (fun x : ℝ ↦ max 0 x) := measurable_const.max measurable_id
  rw [productMultiSeqMeasure_def, hcomp,
    ← Measure.map_map hmax_meas (measurable_pi_apply (i, m)), hmp.map_eq]
  have hae : (fun x : ℝ ↦ max 0 x) =ᵐ[ν i] id := by
    filter_upwards [ae_mem_Ioc_uniformMeasure] with x hx
    exact max_eq_right ((benchmarkUniformA_nonneg i).trans hx.1.le)
  rw [Measure.map_congr hae, Measure.map_id]

/-- Each marginal distribution of the three-sequence uniform benchmark model coincides with
`densityMeasure (benchmarkUniformF i)`. -/
theorem map_benchmarkUniform_eq_densityMeasure (n : ℕ) (i : Fin 3) (m : Fin n) :
    (productMultiSeqMeasure (M := 3) (n := n) (α := fun _ ↦ ℝ)
      (fun k ↦ uniformMeasure (benchmarkUniformA k) (benchmarkUniformB k))).map
        (productMultiSeq (M := 3) (n := n) (α := fun _ ↦ ℝ) (fun _ x ↦ max 0 x) i m) =
      densityMeasure (benchmarkUniformF i) :=
  (map_benchmarkUniform_eq_uniformMeasure n i m).trans
    (densityMeasure_uniformPDFReal_eq_uniformMeasure (benchmarkUniformA_nonneg i)).symm

/-- Each marginal distribution of the three-sequence uniform benchmark model is atomless
(`NullSingletonClass`). -/
theorem nullSingletonClass_map_benchmarkUniform (n : ℕ) (i : Fin 3) (m : Fin n) :
    NullSingletonClass
      ((productMultiSeqMeasure (M := 3) (n := n) (α := fun _ ↦ ℝ)
        (fun k ↦ uniformMeasure (benchmarkUniformA k) (benchmarkUniformB k))).map
          (productMultiSeq (M := 3) (n := n) (α := fun _ ↦ ℝ) (fun _ x ↦ max 0 x) i m)) := by
  rw [map_benchmarkUniform_eq_uniformMeasure]
  exact nullSingletonClass_uniformMeasure

/-- Existence of admissible decoupled Single-DP and quantile-thresholding PI joint policies
achieving at least `(149 / 200) * decoupledMaxSum` on the three-sequence uniform benchmark for
every `n ∈ [5, 10]` and `K ∈ {1, 2}`. -/
theorem exists_decoupled_policies_benchmarkUniform {n K : ℕ} (hn : n ∈ Set.Icc 5 10)
    (hK : K ∈ ({1, 2} : Finset ℕ)) :
    let X := productMultiSeq (M := 3) (n := n) (α := fun _ ↦ ℝ) (fun _ x ↦ max 0 x)
    let P := productMultiSeqMeasure (M := 3) (n := n) (α := fun _ ↦ ℝ)
      (fun i ↦ uniformMeasure (benchmarkUniformA i) (benchmarkUniformB i))
    (∃ (c : Fin 3 → ℕ) (hc : c ∈ BudgetSet 3 n K),
      IsAdmissiblePolicy X (decoupledSamplingRule n K c)
          (decoupledSingleDpStop X P K c hc) K ∧
        iidProphetRatio * decoupledMaxSum X P K ≤
          policyReward X P (decoupledSingleDpStop X P K c hc)) ∧
    (∃ (c : Fin 3 → ℕ) (hc : c ∈ BudgetSet 3 n K),
      IsAdmissiblePolicy X (decoupledSamplingRule n K c)
          (decoupledPiThresholdStop X P K c hc) K ∧
        iidProphetRatio * decoupledMaxSum X P K ≤
          policyReward X P (decoupledPiThresholdStop X P K c hc)) := by
  intro X P
  obtain ⟨hKM, hMKn⟩ := benchmarkUniform_budget_bounds hn hK
  exact ⟨exists_decoupledSingleDpPolicy_ge (isMultiSeqModel_benchmarkUniform n) hKM hMKn,
    exists_decoupledPiThresholdPolicy_ge (isMultiSeqModel_benchmarkUniform n)
      (nullSingletonClass_map_benchmarkUniform n) hKM hMKn⟩

/-- Existence of admissible decoupled Single-DP and quantile-thresholding PI joint policies
achieving at least `149 / 200 = 0.745` of the supremum expected reward over all deterministic
sampling schedules on the three-sequence uniform benchmark for every `n ∈ [5, 10]` and
`K ∈ {1, 2}`. -/
theorem exists_decoupled_policies_sup_benchmarkUniform {n K : ℕ} (hn : n ∈ Set.Icc 5 10)
    (hK : K ∈ ({1, 2} : Finset ℕ)) :
    let X := productMultiSeq (M := 3) (n := n) (α := fun _ ↦ ℝ) (fun _ x ↦ max 0 x)
    let P := productMultiSeqMeasure (M := 3) (n := n) (α := fun _ ↦ ℝ)
      (fun i ↦ uniformMeasure (benchmarkUniformA i) (benchmarkUniformB i))
    (∃ (c : Fin 3 → ℕ) (hc : c ∈ BudgetSet 3 n K),
      IsAdmissiblePolicy X (decoupledSamplingRule n K c)
          (decoupledSingleDpStop X P K c hc) K ∧
        iidProphetRatio *
            sSup {v : ℝ | ∃ (S : Fin n → Finset (Fin 3))
              (T : Fin 3 → (Fin 3 × Fin n → ℝ) → Fin n),
              IsAdmissiblePolicy X (constSamplingRule S) T K ∧ v = policyReward X P T} ≤
          policyReward X P (decoupledSingleDpStop X P K c hc)) ∧
    (∃ (c : Fin 3 → ℕ) (hc : c ∈ BudgetSet 3 n K),
      IsAdmissiblePolicy X (decoupledSamplingRule n K c)
          (decoupledPiThresholdStop X P K c hc) K ∧
        iidProphetRatio *
            sSup {v : ℝ | ∃ (S : Fin n → Finset (Fin 3))
              (T : Fin 3 → (Fin 3 × Fin n → ℝ) → Fin n),
              IsAdmissiblePolicy X (constSamplingRule S) T K ∧ v = policyReward X P T} ≤
          policyReward X P (decoupledPiThresholdStop X P K c hc)) := by
  intro X P
  obtain ⟨hKM, hMKn⟩ := benchmarkUniform_budget_bounds hn hK
  exact ⟨decoupling_approx_ratio_singleDp_sup_of_constSamplingRule
      (isMultiSeqModel_benchmarkUniform n) hKM hMKn,
    decoupling_approx_ratio_piThreshold_sup_of_constSamplingRule
      (isMultiSeqModel_benchmarkUniform n) (nullSingletonClass_map_benchmarkUniform n) hKM hMKn⟩

/-- Smooth surrogate discrete objective `∑ i, (b_i - (b_i - a_i) / (m_i + 1))` agreeing with
`objH` on strictly positive sample counts `m_i ≥ 1` for uniform sequences `U[a_i, b_i]`. -/
noncomputable def uniformRelaxH {M : ℕ} (a b : Fin M → ℝ) (m : Fin M → ℕ) : ℝ :=
  ∑ i : Fin M, (b i - (b i - a i) / ((m i : ℝ) + 1))

/-- Definitional unfolding of `uniformRelaxH`. -/
theorem uniformRelaxH_def {M : ℕ} (a b : Fin M → ℝ) (m : Fin M → ℕ) :
    uniformRelaxH a b m = ∑ i : Fin M, (b i - (b i - a i) / ((m i : ℝ) + 1)) := by
  delta uniformRelaxH; rfl

/-- Quantitative `O(1 / n)` approximation-cost bound for the smooth uniform objective
`uniformRelaxObj` / `uniformRelaxH` on `U[0, 3]`, `U[0.5, 2.5]`, `U[1, 2]` for `n ∈ [5, 10]` and
`K ∈ {1, 2}`. -/
theorem exists_benchmarkUniform_approxCost_bound {n K : ℕ} (hn : n ∈ Set.Icc 5 10)
    (hK : K ∈ ({1, 2} : Finset ℕ)) :
    let a := benchmarkUniformA
    let b := benchmarkUniformB
    let cHat := uniformOptimalC a b n K
    ∃ (nStar : Fin 3 → ℕ) (nCheck : Fin 3 → ℕ),
      nStar ∈ feasibleP1 3 n K ∧ IsMaxOn (uniformRelaxH a b) (feasibleP1 3 n K) nStar ∧
      cHat ∈ domainD 3 (K : ℝ) ∧ IsMaxOn (uniformRelaxObj a b n) (domainD 3 (K : ℝ)) cHat ∧
      nCheck ∈ feasibleP3 3 n K cHat ∧ IsMaxOn (uniformRelaxH a b) (feasibleP3 3 n K cHat) nCheck ∧
      approxCostGen (uniformRelaxH a b) nStar nCheck ≤
        maxGradNorm (uniformRelaxObj a b n) (K : ℝ) * (√(3 : ℝ) / (n : ℝ)) := by
  intro a b cHat
  have hab : ∀ i : Fin 3, a i < b i := benchmarkUniformA_lt_B
  have hn1 : 1 ≤ n := le_trans (by decide) hn.1
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn1)
  have hKM : K ≤ 3 := (benchmarkUniform_budget_bounds hn hK).1
  have hcHat_mem : cHat ∈ domainD 3 (K : ℝ) :=
    uniformOptimalC_benchmarkUniform_mem_domainD hn hK
  have hcHat_max : IsMaxOn (uniformRelaxObj a b n) (domainD 3 (K : ℝ)) cHat :=
    isMaxOn_uniformRelaxObj_uniformOptimalC (by decide) hab hn1 K hcHat_mem
  obtain ⟨hdiff, hbdd⟩ := uniformRelaxObj_smooth_props (M := 3) (n := n) (K := K) a b
  have hGH :
      ∀ m ∈ feasibleP1 3 n K, uniformRelaxObj a b n (scaleVec n m) = uniformRelaxH a b m := by
    intro m _
    rw [uniformRelaxObj_def, uniformRelaxH_def]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [scaleVec_apply, div_mul_cancel₀ _ hn_ne]
  rcases exists_isMaxOn_feasibleP1 (uniformRelaxH a b) hKM with ⟨nStar, hnStar_mem, hnStar_max⟩
  rcases exists_isMaxOn_feasibleP3 (uniformRelaxH a b) hcHat_mem with
    ⟨nCheck, hnCheck_mem, hnCheck_max⟩
  refine ⟨nStar, nCheck, hnStar_mem, hnStar_max, hcHat_mem, hcHat_max, hnCheck_mem, hnCheck_max, ?_⟩
  calc
    approxCostGen (uniformRelaxH a b) nStar nCheck
      ≤ maxGradNorm (uniformRelaxObj a b n) (K : ℝ) * roundingError n cHat nCheck :=
        approxCostGen_le_maxGradNorm_mul_err hn1 hGH hnStar_mem hnStar_max hcHat_mem hcHat_max
          hnCheck_mem hdiff hbdd
    _ ≤ maxGradNorm (uniformRelaxObj a b n) (K : ℝ) * (√(3 : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (roundingError_le_sqrt_div hn1 hnCheck_mem)
          (maxGradNorm_nonneg _ _)

/-- Compact convex interior box `{c ∈ domainD 3 K | ∀ i, 1 / 10 ≤ c i}` on which the exact
three-sequence uniform benchmark objective `objG benchmarkUniformF benchmarkUniformCDF n` is
smooth with uniformly bounded gradient. -/
def benchmarkUniformInteriorBox (K : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {c ∈ domainD 3 (K : ℝ) | ∀ i : Fin 3, (1 / 10 : ℝ) ≤ c i}

theorem benchmarkUniformInteriorBox_def (K : ℕ) :
    benchmarkUniformInteriorBox K =
      domainD 3 (K : ℝ) ∩ {c | ∀ i : Fin 3, (1 / 10 : ℝ) ≤ c i} := by
  delta benchmarkUniformInteriorBox; rfl

theorem convex_benchmarkUniformInteriorBox (K : ℕ) :
    Convex ℝ (benchmarkUniformInteriorBox K) := by
  rw [benchmarkUniformInteriorBox_def]
  refine (convex_domainD 3 (K : ℝ)).inter ?_
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc
    (1 / 10 : ℝ) = a * (1 / 10) + b * (1 / 10) := by linarith
    _ ≤ a * x i + b * y i :=
      add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)

private theorem uniformOptimalC_benchmarkUniform_ge_one_fifth {n K : ℕ} (hn : 20 ≤ n)
    (hK : K ∈ ({1, 2} : Finset ℕ)) (i : Fin 3) :
    (1 / 5 : ℝ) ≤ uniformOptimalC benchmarkUniformA benchmarkUniformB n K i ∧
      uniformOptimalC benchmarkUniformA benchmarkUniformB n K i ≤ 1 := by
  have hn20 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  obtain ⟨hS_pos, hK_cases, hw_lo, hw_hi, hS_lo, hS_hi, hcoord⟩ :=
    uniformOptimalC_benchmarkUniform_coord (le_trans (by decide) hn) hK i
  rw [hcoord]
  refine ⟨(le_div_iff₀ (mul_pos hS_pos hn_pos)).mpr ?_,
    (div_le_one (mul_pos hS_pos hn_pos)).mpr ?_⟩
  · rcases hK_cases with hK1 | hK2 <;> [rw [hK1]; rw [hK2]] <;> nlinarith
  · rcases hK_cases with hK1 | hK2 <;> [rw [hK1]; rw [hK2]] <;> nlinarith

private theorem opNorm_proj_le_one {M : ℕ} (i : Fin M) :
    ‖(EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simp only [EuclideanSpace.proj, PiLp.proj_apply]
  rw [one_mul, Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (norm_nonneg x), sq_abs,
    EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)

private theorem norm_gradient_uniformRelaxObj_le {M n : ℕ} {a b : Fin M → ℝ}
    (hab : ∀ i, a i ≤ b i) (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    {c : EuclideanSpace ℝ (Fin M)} (hc : ∀ i, δ ≤ c i) :
    ‖gradient (uniformRelaxObj a b n) c‖ ≤ (∑ i : Fin M, (b i - a i)) / (δ ^ 2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hterm : ∀ i : Fin M,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin M) ↦ b i - (b i - a i) / (x i * (n : ℝ) + 1))
        (((b i - a i) * (n : ℝ) / (c i * (n : ℝ) + 1) ^ 2) •
          (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)) c := by
    intro i
    let pr : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    have h1 : HasDerivAt (fun t : ℝ ↦ t * (n : ℝ) + 1) (n : ℝ) (c i) := by
      simpa using ((hasDerivAt_id (c i)).mul_const (n : ℝ)).add_const 1
    have hden : c i * (n : ℝ) + 1 ≠ 0 := by nlinarith [hc i]
    have h3 : HasDerivAt (fun t : ℝ ↦ b i - (b i - a i) / (t * (n : ℝ) + 1))
        ((b i - a i) * (n : ℝ) / (c i * (n : ℝ) + 1) ^ 2) (c i) := by
      convert ((h1.inv hden).const_mul (b i - a i)).const_sub (b i) using 1
      · ext t; simp [div_eq_mul_inv]
      · ring
    convert h3.comp_hasFDerivAt c pr.hasFDerivAt using 1
    ext x; simp [pr, mul_comm]
  have hsum_fd : HasFDerivAt (uniformRelaxObj a b n)
      (∑ i : Fin M, ((b i - a i) * (n : ℝ) / (c i * (n : ℝ) + 1) ^ 2) •
        (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)) c := by
    convert (HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i) using 1
    ext x; simp [uniformRelaxObj_def]
  rw [norm_gradient_eq_norm_fderiv, hsum_fd.fderiv]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hba : 0 ≤ b i - a i := sub_nonneg.mpr (hab i)
  have hcoeff_nn : 0 ≤ (b i - a i) * (n : ℝ) / (c i * (n : ℝ) + 1) ^ 2 := by positivity
  rw [norm_smul, Real.norm_of_nonneg hcoeff_nn]
  refine (mul_le_of_le_one_right hcoeff_nn (opNorm_proj_le_one i)).trans ?_
  have hlow : 0 < δ * (n : ℝ) := mul_pos hδ hn_pos
  have hden_le : (δ * (n : ℝ)) ^ 2 ≤ (c i * (n : ℝ) + 1) ^ 2 :=
    pow_le_pow_left₀ hlow.le (by have := mul_le_mul_of_nonneg_right (hc i) hn_pos.le; linarith) 2
  refine (div_le_div_of_nonneg_left (mul_nonneg hba hn_pos.le)
    (sq_pos_of_pos hlow) hden_le).trans_eq ?_
  field_simp [hn_pos.ne', hδ.ne']

private theorem uniformOptimalC_benchmarkUniform_mem_domainD_of_ge_twenty {n K : ℕ} (hn : 20 ≤ n)
    (hK : K ∈ ({1, 2} : Finset ℕ)) :
    uniformOptimalC benchmarkUniformA benchmarkUniformB n K ∈ domainD 3 (K : ℝ) := by
  refine mem_domainD_iff.mpr ⟨fun i ↦ ?_,
    sum_uniformOptimalC_eq (by decide) benchmarkUniformA_lt_B (le_trans (by decide) hn) K⟩
  have hb := uniformOptimalC_benchmarkUniform_ge_one_fifth hn hK i
  exact ⟨le_trans (by norm_num) hb.1, hb.2⟩

/-- Finite-`n` `O(1 / n ^ 2)` approximation-cost bound for the exact sample-maximum objective
`objH` / `objG` on `U[0, 3]`, `U[0.5, 2.5]`, `U[1, 2]` (`n ≥ 20`, `K ∈ {1, 2}`). -/
theorem benchmarkUniform_approxCost_le {n K : ℕ} (hn : 20 ≤ n)
    (hK : K ∈ ({1, 2} : Finset ℕ))
    {nStar : Fin 3 → ℕ} (hnStar_mem : nStar ∈ feasibleP1 3 n K)
    (hnStar_max : IsMaxOn (objH benchmarkUniformF benchmarkUniformCDF) (feasibleP1 3 n K) nStar)
    {nCheck : Fin 3 → ℕ}
    (hnCheck_mem :
      nCheck ∈ feasibleP3 3 n K (uniformOptimalC benchmarkUniformA benchmarkUniformB n K)) :
    approxCost benchmarkUniformF benchmarkUniformCDF nStar nCheck ≤
      maxGradNormOn (objG benchmarkUniformF benchmarkUniformCDF n)
        (benchmarkUniformInteriorBox K) * (√(3 : ℝ) / (n : ℝ)) ∧
    approxCost benchmarkUniformF benchmarkUniformCDF nStar nCheck ≤
      (600 : ℝ) * √(3 : ℝ) / (n : ℝ) ^ 2 := by
  let S := benchmarkUniformInteriorBox K
  let cHat := uniformOptimalC benchmarkUniformA benchmarkUniformB n K
  let U_pos : Set (EuclideanSpace ℝ (Fin 3)) := {c | ∀ i : Fin 3, 0 < c i}
  have hn1 : 1 ≤ n := le_trans (by decide) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn20 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hU_open : IsOpen U_pos := by
    rw [show U_pos = ⋂ i : Fin 3, {c : EuclideanSpace ℝ (Fin 3) | 0 < c i} by ext c; simp [U_pos]]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hSU : S ⊆ U_pos := fun c hc i ↦ lt_of_lt_of_le (by norm_num) (hc.2 i)
  have heqU : ∀ c ∈ U_pos,
      objG benchmarkUniformF benchmarkUniformCDF n c =
        uniformRelaxObj benchmarkUniformA benchmarkUniformB n c := fun c hc ↦ by
    rw [objG_eq_sum_singleG, uniformRelaxObj_def]
    exact Finset.sum_congr rfl fun i _ ↦ singleG_uniformPDFReal_eq (benchmarkUniformA_nonneg i)
      (benchmarkUniformA_lt_B i) (mul_pos (hc i) hnpos)
  have hcHat_mem : cHat ∈ domainD 3 (K : ℝ) :=
    uniformOptimalC_benchmarkUniform_mem_domainD_of_ge_twenty hn hK
  have hcHat_S : cHat ∈ S :=
    ⟨hcHat_mem, fun i ↦ le_trans (by norm_num)
      (uniformOptimalC_benchmarkUniform_ge_one_fifth hn hK i).1⟩
  have hcHat_max :
      IsMaxOn (objG benchmarkUniformF benchmarkUniformCDF n) (domainD 3 (K : ℝ)) cHat :=
    isMaxOn_objG_uniformOptimalC (by decide) benchmarkUniformA_nonneg benchmarkUniformA_lt_B hn1 K
      hcHat_mem fun i ↦ Or.inr (lt_of_lt_of_le (by norm_num)
        (uniformOptimalC_benchmarkUniform_ge_one_fifth hn hK i).1)
  have hnCheck_S : scaleVec n nCheck ∈ S := by
    refine ⟨scaleVec_mem_domainD_of_mem_feasibleP3 hn1 hcHat_mem hnCheck_mem, fun i ↦ ?_⟩
    linarith [(scaleVec_mem_Icc_of_mem_feasibleP3 hn1 hnCheck_mem i).1,
      (uniformOptimalC_benchmarkUniform_ge_one_fifth hn hK i).1,
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 20) hn20]
  obtain ⟨hdiff_rel, hbdd_rel⟩ := uniformRelaxObj_smooth_props (M := 3) (n := n) (K := K)
    benchmarkUniformA benchmarkUniformB
  obtain ⟨hgrad_eq, hdiff, hbdd⟩ := objG_smooth_of_eq_uniformRelaxObj hU_open hSU heqU
    (fun c hc ↦ hdiff_rel c hc.1) (hbdd_rel.mono (by rintro _ ⟨c, hc, rfl⟩; exact ⟨c, hc.1, rfl⟩))
  have hbound1 :
      approxCost benchmarkUniformF benchmarkUniformCDF nStar nCheck ≤
        maxGradNormOn (objG benchmarkUniformF benchmarkUniformCDF n) S * (√(3 : ℝ) / (n : ℝ)) :=
    approxCost_le_maxGradNormOn_mul_sqrt_div benchmarkUniformF benchmarkUniformCDF hn1
      (convex_benchmarkUniformInteriorBox K) hnStar_mem hnStar_max hcHat_mem hcHat_max hcHat_S
      hnCheck_mem hnCheck_S hdiff hbdd
  refine ⟨hbound1, hbound1.trans ?_⟩
  have hsup_le : maxGradNormOn (objG benchmarkUniformF benchmarkUniformCDF n) S ≤
      600 / (n : ℝ) := by
    rw [maxGradNormOn_def]
    refine csSup_le ⟨_, Set.mem_image_of_mem _ hcHat_S⟩ ?_
    rintro _ ⟨c, hc, rfl⟩
    dsimp only; rw [hgrad_eq c hc]
    have hbound := norm_gradient_uniformRelaxObj_le
      (fun i ↦ (benchmarkUniformA_lt_B i).le) hn1 (by norm_num : (0 : ℝ) < 1 / 10) hc.2
    rw [show (∑ i : Fin 3, (benchmarkUniformB i - benchmarkUniformA i)) = 6 by
      rw [Fin.sum_univ_three]; norm_num] at hbound
    refine hbound.trans_eq ?_; field_simp [hnpos.ne']; norm_num
  calc
    maxGradNormOn (objG benchmarkUniformF benchmarkUniformCDF n) S * (√(3 : ℝ) / (n : ℝ))
      ≤ (600 / (n : ℝ)) * (√(3 : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hsup_le (div_nonneg (Real.sqrt_nonneg 3) hnpos.le)
    _ = (600 : ℝ) * √(3 : ℝ) / (n : ℝ) ^ 2 := by ring

/-- Asymptotic vanishing `C_n → 0` as `n → ∞` for the exact sample-maximum objective `objH` /
`objG` on the three-sequence uniform benchmark `U[0, 3]`, `U[0.5, 2.5]`, `U[1, 2]` (`K ∈ {1, 2}`),
obtained from the `O(1 / n ^ 2)` finite-`n` bound `benchmarkUniform_approxCost_le`. -/
theorem tendsto_benchmarkUniform_approxCost_atTop_zero {K : ℕ}
    (hK : K ∈ ({1, 2} : Finset ℕ))
    {nStar : ℕ → Fin 3 → ℕ}
    (hnStar_mem : ∀ᶠ n in atTop, nStar n ∈ feasibleP1 3 n K)
    (hnStar_max : ∀ᶠ n in atTop,
      IsMaxOn (objH benchmarkUniformF benchmarkUniformCDF) (feasibleP1 3 n K) (nStar n))
    {nCheck : ℕ → Fin 3 → ℕ}
    (hnCheck_mem : ∀ᶠ n in atTop,
      nCheck n ∈ feasibleP3 3 n K (uniformOptimalC benchmarkUniformA benchmarkUniformB n K)) :
    Tendsto (fun n ↦ approxCost benchmarkUniformF benchmarkUniformCDF (nStar n) (nCheck n))
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun n : ℕ ↦ (600 : ℝ) * √(3 : ℝ) / ((n : ℝ) ^ 2)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := (600 : ℝ) * √(3 : ℝ))).mul
        (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
          tendsto_natCast_atTop_atTop))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun n ↦ approxCost_nonneg _ _ (nStar n) (nCheck n)) ?_
  filter_upwards [eventually_ge_atTop 20, hnStar_mem, hnStar_max, hnCheck_mem] with
    n hn hsm hsx hchk
  exact (benchmarkUniform_approxCost_le hn hK hsm hsx hchk).2

/-- Explicit sequences `nStar` and `nCheck` solving Problems `P_1` and `P_3` for `n ≥ 20` on the
three-sequence uniform benchmark whose exact approximation cost converges to `0` as `n → ∞`. -/
theorem exists_tendsto_benchmarkUniform_approxCost_atTop_zero {K : ℕ}
    (hK : K ∈ ({1, 2} : Finset ℕ)) :
    ∃ (nStar : ℕ → Fin 3 → ℕ) (nCheck : ℕ → Fin 3 → ℕ),
      (∀ n, nStar n ∈ feasibleP1 3 n K ∧
        IsMaxOn (objH benchmarkUniformF benchmarkUniformCDF) (feasibleP1 3 n K) (nStar n)) ∧
      (∀ᶠ n in atTop,
        nCheck n ∈ feasibleP3 3 n K (uniformOptimalC benchmarkUniformA benchmarkUniformB n K) ∧
        IsMaxOn (objH benchmarkUniformF benchmarkUniformCDF)
          (feasibleP3 3 n K (uniformOptimalC benchmarkUniformA benchmarkUniformB n K))
          (nCheck n)) ∧
      Tendsto (fun n ↦ approxCost benchmarkUniformF benchmarkUniformCDF (nStar n) (nCheck n))
        atTop (𝓝 0) := by
  have hKM : K ≤ 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl <;> omega
  let hP1 := fun n ↦ exists_isMaxOn_feasibleP1 (n := n)
    (objH benchmarkUniformF benchmarkUniformCDF) hKM
  let nStar : ℕ → Fin 3 → ℕ := fun n ↦ (hP1 n).choose
  let hP3 := fun n (hn : 20 ≤ n) ↦ exists_isMaxOn_feasibleP3 (n := n)
    (objH benchmarkUniformF benchmarkUniformCDF)
    (uniformOptimalC_benchmarkUniform_mem_domainD_of_ge_twenty hn hK)
  let nCheck : ℕ → Fin 3 → ℕ := fun n ↦ if hn : 20 ≤ n then (hP3 n hn).choose else fun _ ↦ 0
  have hnCheck_spec : ∀ᶠ n in atTop,
      nCheck n ∈ feasibleP3 3 n K (uniformOptimalC benchmarkUniformA benchmarkUniformB n K) ∧
      IsMaxOn (objH benchmarkUniformF benchmarkUniformCDF)
        (feasibleP3 3 n K (uniformOptimalC benchmarkUniformA benchmarkUniformB n K))
        (nCheck n) := by
    filter_upwards [eventually_ge_atTop 20] with n hn
    simpa only [nCheck, hn, ↓reduceDIte] using (hP3 n hn).choose_spec
  exact ⟨nStar, nCheck, fun n ↦ (hP1 n).choose_spec, hnCheck_spec,
    tendsto_benchmarkUniform_approxCost_atTop_zero hK
      (Eventually.of_forall fun n ↦ (hP1 n).choose_spec.1)
      (Eventually.of_forall fun n ↦ (hP1 n).choose_spec.2)
      (hnCheck_spec.mono fun _ h ↦ h.1)⟩

end Papers.arxiv_2402_02059

end

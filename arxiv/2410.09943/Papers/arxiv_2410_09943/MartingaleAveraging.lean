module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Okhrati, "Dynamic Estimation of
   Learning Rates Using a Non-Linear Autoregressive Model", arXiv:2410.09943 (v2),
   https://arxiv.org/abs/2410.09943. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Adapted

import PaperLib.Probability.BorelCantelli.Conditional
import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Martingale Averaging, Kronecker Convergence, and Cesàro Ratio Limits for Nlar

Almost-sure Cesàro averaging laws for $L^2$ martingale-difference sequences, stopped-truncation
adapted processes multiplied by independent centered noise, deterministic Kronecker averaging,
and `liminf`-positive Cesàro ratio convergence supporting the consistency proofs of Ramin
Okhrati's *Dynamic Estimation of Learning Rates Using a Non-Linear Autoregressive Model*
(`arXiv:2410.09943v2`).

## Main declarations

* `Papers.arxiv_2410_09943.ae_tendsto_inv_mul_sum_martingaleDiff_zero`: almost-sure zero limit
  of `(t : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), W s ω` for an $L^2$ martingale-difference sequence
  `W` satisfying `∑' s, 𝔼[(W (s + 1))^2] / (s + 1)^2 < ∞` (Neveu Proposition IV.6.1 bridge).
* `Papers.arxiv_2410_09943.ae_tendsto_inv_mul_sum_adapted_mul_noise_zero`: almost-sure zero
  limit of `(t : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), Z s ω * ε (s + 1) ω` via predictable
  truncation when `Z` is adapted with `∑' s, (Z (s + 1))^2 / (s + 1)^2 < ∞` a.s. and `ε (s + 1)`
  is centered, `ℱ s`-independent, and has constant finite second moment.
* `Papers.arxiv_2410_09943.tendsto_inv_mul_sum_range_succ_zero_of_summable_div`: deterministic
  Kronecker lemma for `(t : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), x s` under
  `Summable (fun s ↦ |x (s + 1)| / ((s : ℝ) + 1))`.
* `Papers.arxiv_2410_09943.tendsto_ratio_of_cesaro_limits`: convergence of
  `(A t + γ * D t - B t - C t) / (E t + D t)` to `γ` when `A, B, C, E` are `o(t)` and
  `0 < liminf (D t / t)`.

## Source correspondence

* `sections/appendix.tex`: averaging and ratio-limit bridges used by the consistency
  theorems for `nlarBasicEstimator`, `nlarMomentumEstimator`, and `nlarSimpleMomentumEstimator`.

## Formalization Notes

None for the averaging lemmas in this module; see `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_09943

/-! ### Martingale Difference Averaging -/

section MartingaleDiffAveraging

private lemma tendsto_add_const_div_nat_one (c : ℝ) :
    Tendsto (fun t : ℕ ↦ ((t : ℝ) + c) / (t : ℝ)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun t : ℕ ↦ (1 : ℝ) + c * (t : ℝ)⁻¹) atTop (𝓝 (1 + c * 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
  rw [mul_zero, add_zero] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp ht)
  field_simp [ht0]

/-- Strong law of large numbers for an $L^2$ martingale-difference sequence `W` on a probability
space satisfying `Summable (fun s : ℕ ↦ (∫ ω, (W (s + 1) ω) ^ 2 ∂μ) / ((s : ℝ) + 1) ^ 2)`:
almost surely, `(t : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), W s ω → 0` as `t → ∞`. -/
theorem ae_tendsto_inv_mul_sum_martingaleDiff_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {W : ℕ → Ω → ℝ}
    (hW : IsMartingaleDifference W ℱ μ)
    (hW_L2 : ∀ s, MemLp (W s) 2 μ)
    (hsum : Summable (fun s : ℕ ↦ (∫ ω, (W (s + 1) ω) ^ 2 ∂μ) / ((s : ℝ) + 1) ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), W s ω) atTop (𝓝 0) := by
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hb_pos : ∀ n, 0 < b n := fun _ ↦ by positivity
  have hb_mono : Monotone b := fun _ _ hij ↦ by dsimp only [b]; gcongr
  have hb_top : Tendsto b atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  let g : ℕ → Ω → ℝ := fun n ω ↦ (1 / b n ^ 2) * μ[fun ω' ↦ ‖W n ω'‖ ^ 2 | ℱ n] ω
  have hg_int : ∀ n, Integrable (g n) μ := fun n ↦ integrable_condExp.const_mul (1 / b n ^ 2)
  have hg_nn : ∀ n, 0 ≤ᵐ[μ] g n := fun n ↦
    (condExp_nonneg (m := ℱ n) (ae_of_all _ fun ω' ↦ sq_nonneg ‖W n ω'‖)).mono
      fun _ hω ↦ mul_nonneg (by positivity) hω
  have hg_succ : ∀ s : ℕ,
      ∫ ω, g (s + 1) ω ∂μ ≤ (∫ ω, (W (s + 1) ω) ^ 2 ∂μ) / ((s : ℝ) + 1) ^ 2 := fun s ↦ by
    dsimp only [g, b]
    rw [integral_const_mul, integral_condExp (ℱ.le (s + 1))]
    simp only [Real.norm_eq_abs, sq_abs, one_div]
    rw [← div_eq_inv_mul]
    have hint_nn : 0 ≤ ∫ ω, (W (s + 1) ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hden_le : ((s : ℝ) + 1) ^ 2 ≤ (((s + 1 : ℕ) : ℝ) + 1) ^ 2 := by
      push_cast; gcongr; linarith
    exact div_le_div_of_nonneg_left hint_nn (by positivity) hden_le
  have hsum_int : Summable (fun n ↦ ∫ ω, g n ω ∂μ) :=
    (summable_nat_add_iff 1).mp <|
      Summable.of_nonneg_of_le (fun s ↦ integral_nonneg_of_ae (hg_nn (s + 1))) hg_succ hsum
  filter_upwards [ae_summable_of_nonneg_of_summable_integral hg_int hg_nn hsum_int,
    hW.ae_tendsto_inv_smul_martingaleSum_zero_on_event hW_L2 hb_pos hb_mono hb_top]
    with ω hsum_ω hlim_ω
  have hshift : Tendsto
      (fun t : ℕ ↦ ((t : ℝ) + 2)⁻¹ * ∑ s ∈ Finset.range (t + 1), W s ω) atTop (𝓝 0) := by
    have hcomp := (hlim_ω hsum_ω).comp (tendsto_add_atTop_nat 1)
    refine hcomp.congr fun t ↦ ?_
    simp only [Function.comp_apply, b, martingaleSum_def, smul_eq_mul]
    push_cast
    ring_nf
  have hprod := (tendsto_add_const_div_nat_one 2).mul hshift
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp ht)
  have ht2 : (t : ℝ) + 2 ≠ 0 := by positivity
  field_simp [ht0, ht2]

end MartingaleDiffAveraging

/-! ### Stopped Truncation for Adapted Processes Multiplied by Independent Noise -/

section AdaptedMulNoise

private noncomputable def weightedSqPrefix {Ω : Type*} (Z : ℕ → Ω → ℝ) (s : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (s + 1), (Z j ω) ^ 2 / ((j : ℝ) + 1) ^ 2

private lemma stronglyMeasurable_weightedSqPrefix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} (hZ : StronglyAdapted ℱ Z) (s : ℕ) :
    StronglyMeasurable[ℱ s] (weightedSqPrefix Z s) := by
  rw [show weightedSqPrefix Z s =
      ∑ j ∈ Finset.range (s + 1), fun ω ↦ (Z j ω) ^ 2 / ((j : ℝ) + 1) ^ 2 by
    ext ω; simp only [weightedSqPrefix, Finset.sum_apply]]
  refine Finset.stronglyMeasurable_sum _ fun j hj ↦ ?_
  have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact (((hZ j).mono (ℱ.mono hjs)).pow 2).div stronglyMeasurable_const

private def truncEvent {Ω : Type*} (Z : ℕ → Ω → ℝ) (K s : ℕ) : Set Ω :=
  {ω | weightedSqPrefix Z s ω ≤ (K : ℝ)}

private lemma measurableSet_truncEvent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} (hZ : StronglyAdapted ℱ Z) (K s : ℕ) :
    MeasurableSet[ℱ s] (truncEvent Z K s) :=
  (stronglyMeasurable_weightedSqPrefix hZ s).measurableSet_le stronglyMeasurable_const

private noncomputable def truncProcess {Ω : Type*} (Z : ℕ → Ω → ℝ) (K s : ℕ) (ω : Ω) : ℝ :=
  (truncEvent Z K s).indicator (Z s) ω

private lemma stronglyMeasurable_truncProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} (hZ : StronglyAdapted ℱ Z) (K s : ℕ) :
    StronglyMeasurable[ℱ s] (truncProcess Z K s) :=
  (hZ s).indicator (measurableSet_truncEvent hZ K s)

private lemma abs_truncProcess_le {Ω : Type*} (Z : ℕ → Ω → ℝ) (K s : ℕ) (ω : Ω) :
    |truncProcess Z K s ω| ≤ ((s : ℝ) + 1) * Real.sqrt K := by
  dsimp only [truncProcess]
  by_cases hω : ω ∈ truncEvent Z K s
  · rw [Set.indicator_of_mem hω]
    have hterm : (Z s ω) ^ 2 / ((s : ℝ) + 1) ^ 2 ≤ weightedSqPrefix Z s ω := by
      dsimp only [weightedSqPrefix]
      exact Finset.single_le_sum (f := fun j ↦ (Z j ω) ^ 2 / ((j : ℝ) + 1) ^ 2)
        (fun j _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self s))
    have hdiv_le : (Z s ω) ^ 2 / ((s : ℝ) + 1) ^ 2 ≤ (K : ℝ) := hterm.trans hω
    have hsq_le : (Z s ω) ^ 2 ≤ ((s : ℝ) + 1) ^ 2 * (K : ℝ) := by
      have hpos : (0 : ℝ) < ((s : ℝ) + 1) ^ 2 := by positivity
      exact (div_le_iff₀' hpos).mp hdiv_le
    calc |Z s ω| = Real.sqrt ((Z s ω) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (((s : ℝ) + 1) ^ 2 * (K : ℝ)) := Real.sqrt_le_sqrt hsq_le
      _ = ((s : ℝ) + 1) * Real.sqrt K := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  · rw [Set.indicator_of_notMem hω, abs_zero]
    positivity

private lemma sum_truncProcess_sq_div_le {Ω : Type*} (Z : ℕ → Ω → ℝ) (K N : ℕ) (ω : Ω) :
    ∑ s ∈ Finset.range N, (truncProcess Z K (s + 1) ω) ^ 2 / ((s : ℝ) + 1) ^ 2 ≤
      4 * (K : ℝ) := by
  classical
  let S : Finset ℕ := (Finset.range N).filter fun s ↦ ω ∈ truncEvent Z K (s + 1)
  have hsum_eq : ∑ s ∈ Finset.range N, (truncProcess Z K (s + 1) ω) ^ 2 / ((s : ℝ) + 1) ^ 2 =
      ∑ s ∈ S, (Z (s + 1) ω) ^ 2 / ((s : ℝ) + 1) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N)
        (fun s ↦ ω ∈ truncEvent Z K (s + 1))]
    have h0 : ∑ s ∈ (Finset.range N).filter (fun s ↦ ω ∉ truncEvent Z K (s + 1)),
        (truncProcess Z K (s + 1) ω) ^ 2 / ((s : ℝ) + 1) ^ 2 = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        simp [truncProcess, Set.indicator_of_notMem (Finset.mem_filter.mp hs).2]
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun s hs ↦ by
      simp [truncProcess, Set.indicator_of_mem (Finset.mem_filter.mp hs).2]
  rw [hsum_eq]
  rcases S.eq_empty_or_nonempty with hS0 | hSne
  · rw [hS0, Finset.sum_empty]; positivity
  · let s₀ : ℕ := S.max' hSne
    have hs₀_mem : ω ∈ truncEvent Z K (s₀ + 1) := (Finset.mem_filter.mp (S.max'_mem hSne)).2
    have hstep : ∑ s ∈ S, (Z (s + 1) ω) ^ 2 / ((s : ℝ) + 1) ^ 2 ≤
        ∑ s ∈ S, 4 * ((Z (s + 1) ω) ^ 2 / (((s + 1 : ℕ) : ℝ) + 1) ^ 2) := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have hden_le : (((s + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * ((s : ℝ) + 1) ^ 2 := by
        have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        push_cast; nlinarith
      have hsq_nn : 0 ≤ (Z (s + 1) ω) ^ 2 := sq_nonneg _
      have hdiv_le := div_le_div_of_nonneg_left hsq_nn (by positivity) hden_le
      calc (Z (s + 1) ω) ^ 2 / ((s : ℝ) + 1) ^ 2
          = 4 * ((Z (s + 1) ω) ^ 2 / (4 * ((s : ℝ) + 1) ^ 2)) := by field_simp
        _ ≤ 4 * ((Z (s + 1) ω) ^ 2 / (((s + 1 : ℕ) : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
    have himg : ∑ s ∈ S, (Z (s + 1) ω) ^ 2 / (((s + 1 : ℕ) : ℝ) + 1) ^ 2 =
        ∑ j ∈ S.image (· + 1), (Z j ω) ^ 2 / ((j : ℝ) + 1) ^ 2 :=
      (Finset.sum_image (f := fun j ↦ (Z j ω) ^ 2 / ((j : ℝ) + 1) ^ 2)
        fun _ _ _ _ h ↦ Nat.add_right_cancel h).symm
    have hsub : S.image (· + 1) ⊆ Finset.range (s₀ + 2) := by
      intro j hj
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.add_le_add_right (S.le_max' s hs) 1))
    have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun j ↦ (Z j ω) ^ 2 / ((j : ℝ) + 1) ^ 2) hsub
      fun j _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
    calc ∑ s ∈ S, (Z (s + 1) ω) ^ 2 / ((s : ℝ) + 1) ^ 2
        ≤ 4 * ∑ s ∈ S, (Z (s + 1) ω) ^ 2 / (((s + 1 : ℕ) : ℝ) + 1) ^ 2 := by
          rwa [Finset.mul_sum]
      _ = 4 * ∑ j ∈ S.image (· + 1), (Z j ω) ^ 2 / ((j : ℝ) + 1) ^ 2 := by rw [himg]
      _ ≤ 4 * weightedSqPrefix Z (s₀ + 1) ω :=
          mul_le_mul_of_nonneg_left hsub_le (by norm_num)
      _ ≤ 4 * (K : ℝ) := mul_le_mul_of_nonneg_left hs₀_mem (by norm_num)

private lemma truncProcess_indepFun_noise {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {Z ε : ℕ → Ω → ℝ}
    (hZ : StronglyAdapted ℱ Z)
    (hε_indep : ∀ s, Indep (MeasurableSpace.comap (ε (s + 1)) inferInstance) (ℱ s) μ)
    (K s : ℕ) :
    truncProcess Z K s ⟂ᵢ[μ] ε (s + 1) := by
  refine (IndepFun_iff_Indep (truncProcess Z K s) (ε (s + 1)) μ).mpr ?_
  exact indep_of_indep_of_le (hε_indep s).symm
    ((stronglyMeasurable_truncProcess hZ K s).measurable.comap_le) le_rfl

private lemma truncProcess_memLp_two {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ : StronglyAdapted ℱ Z) (K s : ℕ) :
    MemLp (truncProcess Z K s) 2 μ := by
  refine MemLp.of_bound
    ((stronglyMeasurable_truncProcess hZ K s).mono (ℱ.le s)).aestronglyMeasurable
    (((s : ℝ) + 1) * Real.sqrt K) (ae_of_all _ fun ω ↦ ?_)
  simpa only [Real.norm_eq_abs] using abs_truncProcess_le Z K s ω

private lemma trunc_mul_noise_tendsto_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {Z ε η : ℕ → Ω → ℝ}
    (hZ : StronglyAdapted ℱ Z)
    (hε_meas : ∀ s, Measurable (ε (s + 1)))
    (hη_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (η s))
    (hη_ae : ∀ s, ε (s + 1) =ᵐ[μ] η s)
    (hε_int0 : ∀ s, ∫ ω, ε (s + 1) ω ∂μ = 0)
    (hε_L2 : ∀ s, MemLp (ε (s + 1)) 2 μ)
    {e : ℝ} (he : ∀ s, ∫ ω, (ε (s + 1) ω) ^ 2 ∂μ = e)
    (hε_indep : ∀ s, Indep (MeasurableSpace.comap (ε (s + 1)) inferInstance) (ℱ s) μ)
    (K : ℕ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), truncProcess Z K s ω * η s ω)
      atTop (𝓝 0) := by
  let W : ℕ → Ω → ℝ := fun s ω ↦ truncProcess Z K s ω * η s ω
  have hW_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (W s) := fun s ↦
    ((stronglyMeasurable_truncProcess hZ K s).mono (ℱ.mono (Nat.le_succ s))).mul (hη_meas s)
  have hW_L2 : ∀ s, MemLp (W s) 2 μ := fun s ↦ by
    have hη_L2 : MemLp (η s) 2 μ := (hε_L2 s).ae_eq (hη_ae s)
    refine hη_L2.of_le_mul (c := ((s : ℝ) + 1) * Real.sqrt K)
      (((hW_meas s).mono (ℱ.le (s + 1))).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_truncProcess_le Z K s ω) (abs_nonneg _)
  have hW_int : ∀ s, Integrable (W s) μ := fun s ↦ (hW_L2 s).integrable one_le_two
  have hW_md : IsMartingaleDifference W ℱ μ := by
    rw [isMartingaleDifference_iff]
    refine ⟨hW_meas, hW_int, fun s ↦ ?_⟩
    have hZK_ε_int : Integrable (truncProcess Z K s * ε (s + 1)) μ :=
      (truncProcess_indepFun_noise hZ hε_indep K s).integrable_mul
        ((truncProcess_memLp_two hZ K s).integrable one_le_two)
        ((hε_L2 s).integrable one_le_two)
    have hW_ae_eq : W s =ᵐ[μ] truncProcess Z K s * ε (s + 1) :=
      (hη_ae s).symm.mono fun ω hω ↦ by simp only [W, Pi.mul_apply, hω]
    have hpull := condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_truncProcess hZ K s)
      hZK_ε_int ((hε_L2 s).integrable one_le_two)
    have hce_indep : μ[ε (s + 1) | ℱ s] =ᵐ[μ] fun _ ↦ ∫ ω, ε (s + 1) ω ∂μ :=
      condExp_indep_eq (measurable_iff_comap_le.mp (hε_meas s)) (ℱ.le s)
        (Measurable.of_comap_le le_rfl).stronglyMeasurable (hε_indep s)
    filter_upwards [condExp_congr_ae hW_ae_eq, hpull, hce_indep] with ω h1 h2 h3
    simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 h3 ⊢
    rw [h1, h2, h3, hε_int0 s, mul_zero]
  have he_nn : 0 ≤ e := by rw [← he 0]; exact integral_nonneg fun _ ↦ sq_nonneg _
  have hsq_eq : ∀ s : ℕ, (∫ ω, (W (s + 1) ω) ^ 2 ∂μ) / ((s : ℝ) + 1) ^ 2 =
      e * ∫ ω, (truncProcess Z K (s + 1) ω) ^ 2 / ((s : ℝ) + 1) ^ 2 ∂μ := fun s ↦ by
    have hsq_ae : (fun ω ↦ (W (s + 1) ω) ^ 2) =ᵐ[μ]
        fun ω ↦ (truncProcess Z K (s + 1) ω) ^ 2 * (ε (s + 2) ω) ^ 2 :=
      (hη_ae (s + 1)).symm.mono fun ω hω ↦ by dsimp only [W]; rw [hω, mul_pow]
    have hind_sq :
        (fun ω ↦ (truncProcess Z K (s + 1) ω) ^ 2) ⟂ᵢ[μ] (fun ω ↦ (ε (s + 2) ω) ^ 2) :=
      (truncProcess_indepFun_noise hZ hε_indep K (s + 1)).comp
        (continuous_pow 2).measurable (continuous_pow 2).measurable
    have hZK_sq_sm : AEStronglyMeasurable (fun ω ↦ (truncProcess Z K (s + 1) ω) ^ 2) μ :=
      (((stronglyMeasurable_truncProcess hZ K (s + 1)).mono
        (ℱ.le (s + 1))).pow 2).aestronglyMeasurable
    have hε_sq_sm : AEStronglyMeasurable (fun ω ↦ (ε (s + 2) ω) ^ 2) μ :=
      ((hε_meas (s + 1)).pow_const 2).stronglyMeasurable.aestronglyMeasurable
    rw [integral_congr_ae hsq_ae, hind_sq.integral_fun_mul_eq_mul_integral hZK_sq_sm hε_sq_sm,
      he (s + 1), integral_div]
    ring
  have hterm_int : ∀ s : ℕ,
      Integrable (fun ω ↦ (truncProcess Z K (s + 1) ω) ^ 2 / ((s : ℝ) + 1) ^ 2) μ := fun s ↦
    ((truncProcess_memLp_two hZ K (s + 1)).integrable_sq).div_const _
  have hsum_sq : Summable (fun s : ℕ ↦ (∫ ω, (W (s + 1) ω) ^ 2 ∂μ) / ((s : ℝ) + 1) ^ 2) := by
    refine summable_of_sum_range_le
      (fun s ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))
      (c := e * (4 * (K : ℝ))) fun N ↦ ?_
    simp_rw [hsq_eq]
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun s _ ↦ hterm_int s]
    refine mul_le_mul_of_nonneg_left ?_ he_nn
    refine (integral_mono (integrable_finsetSum _ fun s _ ↦ hterm_int s) (integrable_const _)
      (fun ω ↦ sum_truncProcess_sq_div_le Z K N ω)).trans_eq ?_
    simp
  exact ae_tendsto_inv_mul_sum_martingaleDiff_zero hW_md hW_L2 hsum_sq

/-- Almost-sure averaging to `0` for an `ℱ`-adapted process `Z` multiplied by independent centered
finite-variance noise `ε (s + 1)` whenever `∑ s, (Z (s + 1) ω)^2 / (s + 1)^2 < ∞` a.s. -/
theorem ae_tendsto_inv_mul_sum_adapted_mul_noise_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {Z ε : ℕ → Ω → ℝ}
    (hZ : StronglyAdapted ℱ Z)
    (hε_meas : ∀ s, Measurable (ε (s + 1)))
    (hε_ae_adp : ∀ s, ∃ η : Ω → ℝ, StronglyMeasurable[ℱ (s + 1)] η ∧ ε (s + 1) =ᵐ[μ] η)
    (hε_int0 : ∀ s, ∫ ω, ε (s + 1) ω ∂μ = 0)
    (hε_L2 : ∀ s, MemLp (ε (s + 1)) 2 μ)
    (hε_var : ∃ e : ℝ, ∀ s, ∫ ω, (ε (s + 1) ω) ^ 2 ∂μ = e)
    (hε_indep : ∀ s, Indep (MeasurableSpace.comap (ε (s + 1)) inferInstance) (ℱ s) μ)
    (hZ_sum : ∀ᵐ ω ∂μ, Summable (fun s : ℕ ↦ (Z (s + 1) ω) ^ 2 / ((s : ℝ) + 1) ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), Z s ω * ε (s + 1) ω)
      atTop (𝓝 0) := by
  let η : ℕ → Ω → ℝ := fun s ↦ (hε_ae_adp s).choose
  have hη_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (η s) := fun s ↦ (hε_ae_adp s).choose_spec.1
  have hη_ae : ∀ s, ε (s + 1) =ᵐ[μ] η s := fun s ↦ (hε_ae_adp s).choose_spec.2
  obtain ⟨e, he⟩ := hε_var
  have hK_conv : ∀ K : ℕ, ∀ᵐ ω ∂μ, Tendsto
      (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), truncProcess Z K s ω * η s ω)
      atTop (𝓝 0) :=
    trunc_mul_noise_tendsto_zero hZ hε_meas hη_meas hη_ae hε_int0 hε_L2 he hε_indep
  filter_upwards [ae_all_iff.mpr hK_conv, ae_all_iff.mpr hη_ae, hZ_sum]
    with ω hω_K hω_η hω_sum
  have hsum_shifted :
      Summable (fun s : ℕ ↦ (Z (s + 1) ω) ^ 2 / (((s + 1 : ℕ) : ℝ) + 1) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun s ↦ div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (by push_cast; gcongr; linarith))
      hω_sum
  have hsum_all : Summable (fun j : ℕ ↦ (Z j ω) ^ 2 / ((j : ℝ) + 1) ^ 2) :=
    (summable_nat_add_iff 1).mp hsum_shifted
  obtain ⟨K, hK⟩ := exists_nat_ge (∑' j : ℕ, (Z j ω) ^ 2 / ((j : ℝ) + 1) ^ 2)
  refine (hω_K K).congr fun t ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hmem : ω ∈ truncEvent Z K s :=
    (hsum_all.sum_le_tsum (Finset.range (s + 1)) fun j _ ↦
      div_nonneg (sq_nonneg _) (sq_nonneg _)).trans hK
  simp only [truncProcess, Set.indicator_of_mem hmem, hω_η s]

end AdaptedMulNoise

/-! ### Deterministic Kronecker Averaging and Cesàro Ratio Limits -/

section DeterministicAveraging

/-- Deterministic Kronecker averaging lemma: if `∑ s, |x (s + 1)| / (s + 1) < ∞`, then
`(t : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), x s → 0` as `t → ∞`. -/
theorem tendsto_inv_mul_sum_range_succ_zero_of_summable_div {x : ℕ → ℝ}
    (hx : Summable (fun s : ℕ ↦ |x (s + 1)| / ((s : ℝ) + 1))) :
    Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), x s) atTop (𝓝 0) := by
  let b : ℕ → ℝ := fun s ↦ (s : ℝ) + 1
  have hb0 : 0 < b 0 := by simp [b]
  have hb_mono : Monotone b := fun _ _ hij ↦ by dsimp only [b]; gcongr
  have hb_top : Tendsto b atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hx_shift : Summable (fun s : ℕ ↦ |x (s + 1)| / b (s + 1)) :=
    Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (abs_nonneg _) (by dsimp only [b]; positivity))
      (fun s ↦ div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (by dsimp only [b]; push_cast; linarith))
      hx
  have hx_all : Summable (fun s : ℕ ↦ |x s| / b s) := (summable_nat_add_iff 1).mp hx_shift
  have hkron := Real.tendsto_inv_mul_sum_range_succ_zero_of_summable_div hb0 hb_mono hb_top hx_all
  have habs_lim : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.range (t + 1), |x s|)
      atTop (𝓝 0) := by
    have hprod := (tendsto_add_const_div_nat_one 1).mul hkron
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp ht)
    have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [b]
    field_simp [ht0, ht1]
  refine squeeze_zero_norm (fun t ↦ ?_) habs_lim
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg t))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.mpr (Nat.cast_nonneg t))

/-- Ratio convergence from Cesàro `o(t)` terms and `liminf (D t / t) > 0`: if `A, B, C, E` are
`o(t)`, `D t ≥ 0`, and `∃ c > 0, ∀ᶠ t in atTop, c ≤ D t / t`, then
`(A t + γ * D t - B t - C t) / (E t + D t) → γ` as `t → ∞`. -/
theorem tendsto_ratio_of_cesaro_limits {A B C D E : ℕ → ℝ} {γ : ℝ}
    (hA : Tendsto (fun t : ℕ ↦ A t / (t : ℝ)) atTop (𝓝 0))
    (hB : Tendsto (fun t : ℕ ↦ B t / (t : ℝ)) atTop (𝓝 0))
    (hC : Tendsto (fun t : ℕ ↦ C t / (t : ℝ)) atTop (𝓝 0))
    (hE : Tendsto (fun t : ℕ ↦ E t / (t : ℝ)) atTop (𝓝 0))
    (hD_nonneg : ∀ t, 0 ≤ D t)
    (hD_liminf : ∃ c > 0, ∀ᶠ t in atTop, c ≤ D t / (t : ℝ)) :
    Tendsto (fun t : ℕ ↦ (A t + γ * D t - B t - C t) / (E t + D t)) atTop (𝓝 γ) := by
  obtain ⟨c, hc_pos, hc_ev⟩ := hD_liminf
  have hD_pos_ev : ∀ᶠ t : ℕ in atTop, 0 < (t : ℝ) ∧ 0 < D t ∧ c * (t : ℝ) ≤ D t := by
    filter_upwards [hc_ev] with t ht
    have hdiv_pos : 0 < D t / (t : ℝ) := hc_pos.trans_le ht
    have ht_pos : 0 < (t : ℝ) :=
      (div_pos_iff.mp hdiv_pos).elim And.right fun h ↦ absurd h.1 (not_lt.mpr (hD_nonneg t))
    have hc_mul : c * (t : ℝ) ≤ D t := (le_div_iff₀ ht_pos).mp ht
    exact ⟨ht_pos, (mul_pos hc_pos ht_pos).trans_le hc_mul, hc_mul⟩
  have h_div_D : ∀ {X : ℕ → ℝ}, Tendsto (fun t : ℕ ↦ X t / (t : ℝ)) atTop (𝓝 0) →
      Tendsto (fun t : ℕ ↦ X t / D t) atTop (𝓝 0) := fun {X} hX ↦ by
    have hbd : Tendsto (fun t : ℕ ↦ c⁻¹ * |X t / (t : ℝ)|) atTop (𝓝 0) := by
      simpa only [abs_zero, mul_zero] using hX.abs.const_mul c⁻¹
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [hD_pos_ev] with t ⟨ht_pos, hDt_pos, hc_mul⟩
    have hinv_le : (t : ℝ) / D t ≤ c⁻¹ := by
      rw [div_le_iff₀ hDt_pos, inv_mul_eq_div, le_div_iff₀ hc_pos]
      linarith
    have hratio : X t / D t = (X t / (t : ℝ)) * ((t : ℝ) / D t) := by
      field_simp [ht_pos.ne', hDt_pos.ne']
    rw [Real.norm_eq_abs, hratio, abs_mul,
      abs_of_nonneg (div_nonneg ht_pos.le hDt_pos.le), mul_comm]
    exact mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
  have hA_D := h_div_D hA
  have hB_D := h_div_D hB
  have hC_D := h_div_D hC
  have hE_D := h_div_D hE
  have hnum : Tendsto (fun t : ℕ ↦ A t / D t + γ - B t / D t - C t / D t) atTop (𝓝 γ) := by
    simpa only [zero_add, sub_zero] using ((hA_D.add tendsto_const_nhds).sub hB_D).sub hC_D
  have hden : Tendsto (fun t : ℕ ↦ E t / D t + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using hE_D.add tendsto_const_nhds
  have hquot : Tendsto
      (fun t : ℕ ↦ (A t / D t + γ - B t / D t - C t / D t) / (E t / D t + 1)) atTop (𝓝 γ) := by
    have hdiv := hnum.div hden one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  refine hquot.congr' ?_
  filter_upwards [hD_pos_ev, hden.eventually_ne one_ne_zero] with t ⟨_, hDt_pos, _⟩ hden_ne
  have hDt_ne : D t ≠ 0 := hDt_pos.ne'
  have hED_ne : E t + D t ≠ 0 := by
    intro h0
    apply hden_ne
    calc E t / D t + 1 = (E t + D t) / D t := by field_simp [hDt_ne]
      _ = 0 := by rw [h0, zero_div]
  field_simp [hDt_ne, hED_ne]

end DeterministicAveraging

end Papers.arxiv_2410_09943

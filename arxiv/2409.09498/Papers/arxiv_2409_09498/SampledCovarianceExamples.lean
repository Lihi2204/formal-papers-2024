module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamedou Ould-Haye, Anne Philippe,
   "Asymptotics for irregularly observed long memory processes", arXiv:2409.09498v2,
   https://arxiv.org/abs/2409.09498v1, DOI: https://doi.org/10.1016/j.spa.2025.104631. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Probability.Distributions.Pareto
public import Papers.arxiv_2409_09498.RenewalTechnical
public import Papers.arxiv_2409_09498.SampledCovariance
public import TauCeti.Probability.Distributions.Zipf.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Papers.arxiv_2409_09498.SampledCovarianceAsymptotics
import TauCeti.NumberTheory.LSeries.RiemannZeta
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Pareto.Quantile
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Distributions.Zipf.Cdf
import TauCeti.Probability.Distributions.Zipf.Moments
import TauCeti.Probability.Independence.InfinitePi

/-!
# Discrete Pareto Renewal Sampling and Harmonic Mean Asymptotics

Formalizes the discrete Pareto (Riemann zeta) renewal family and the expected harmonic mean
asymptotics for uniform random variables from Section 2 of Ould-Haye and Philippe
(`arXiv:2409.09498`) under standard Lean axioms:

1. **Discrete Pareto (Riemann zeta) distribution**: Riemann zeta normalization
   `P(Δ₁ = k) = ζ(1 + α)⁻¹ k^{-(1 + α)}` on `{1, 2, ...}`, sum-integral tail asymptotics
   `n^α P(Δ₁ ≥ n) → (α ζ(1 + α))⁻¹`, `HasHeavyTail` and infinite-mean verification for
   `0 < α ≤ 1`, quantile asymptotics `b_h / h^{1/α} → (α ζ(1 + α))^{-1/α}` (`6 / π²` at `α = 1`),
   `ℓ*(b_h) / (ℓ(b_h) log h) → 1` at `α = 1`, sampled memory parameter `d_Y = (2d + α - 1)/(2α)`,
   explicit `σ_Y(h)` asymptotics for `0 < α < 1` and `α = 1`, and `α = 1 / 2` counterexamples.
2. **Expected harmonic mean of uniform random variables**: positive-lower-bound inverse-renewal
   expectation limit `𝔼[(T_n / b_n * (ℓ(b_n) / ℓ*(b_n)))⁻¹] → 1` (together with an explicit
   `(0, ∞)` counterexample showing failure without a positive lower support bound), reciprocal
   `Unif(0, 1) → Pareto(1, 1)` law, `b_n = n` (`n ≥ 2`), `ℓ*(n) = log n`, and
   `(log n) * 𝔼[n / ∑_{j=0}^{n-1} U_j⁻¹] → 1`.

## Main declarations

- `Papers.«arxiv-2409.09498».discreteParetoRealConst`,
  `Papers.«arxiv-2409.09498».tsum_discretePareto_rpow`,
  `Papers.«arxiv-2409.09498».discreteParetoMeasure`,
  `Papers.«arxiv-2409.09498».isProbabilityMeasure_discreteParetoMeasure`,
  `Papers.«arxiv-2409.09498».discreteParetoMeasure_singleton_nat`,
  `Papers.«arxiv-2409.09498».discreteParetoMeasure_Iic_zero`
- `Papers.«arxiv-2409.09498».tendsto_discretePareto_tail_mul_rpow`,
  `Papers.«arxiv-2409.09498».hasHeavyTail_discreteParetoMeasure`,
  `Papers.«arxiv-2409.09498».tendsto_renewalQuantile_discretePareto_div_rpow`,
  `Papers.«arxiv-2409.09498».tendsto_renewalQuantile_discretePareto_one_div`,
  `Papers.«arxiv-2409.09498».tendsto_logSlowVar_div_ell_discretePareto_one`,
  `Papers.«arxiv-2409.09498».remark1_memory_parameter`,
  `Papers.«arxiv-2409.09498».tendsto_sampledDiscAutocov_discretePareto_lt_one`,
  `Papers.«arxiv-2409.09498».tendsto_sampledDiscAutocov_discretePareto_one`
- `Papers.«arxiv-2409.09498».remark1_quantile_exponent_counterexample`,
  `Papers.«arxiv-2409.09498».remark1_line249_constant_counterexample`,
  `Papers.«arxiv-2409.09498».tendsto_integral_inv_renewalWalk_alpha_one_of_pos_lower_bound`,
  `Papers.«arxiv-2409.09498».tendsto_integral_inv_renewalWalk_alpha_one`,
  `Papers.«arxiv-2409.09498».log_lim_support_counterexample`,
  `Papers.«arxiv-2409.09498».tendsto_log_mul_integral_harmonic_uniform`

## Source correspondence

In `subsampling.tex` (Section 2, lines 212–277):
- Remark 1 (`subsampling.tex:212-254`): `discreteParetoMeasure`,
  `tendsto_discretePareto_tail_mul_rpow`, `hasHeavyTail_discreteParetoMeasure`,
  `tendsto_renewalQuantile_discretePareto_div_rpow`,
  `tendsto_logSlowVar_div_ell_discretePareto_one`,
  `remark1_memory_parameter` (`subsampling.tex:239`),
  `tendsto_sampledDiscAutocov_discretePareto_lt_one`,
  `tendsto_sampledDiscAutocov_discretePareto_one`,
  `remark1_quantile_exponent_counterexample` (`subsampling.tex:244`), and
  `remark1_line249_constant_counterexample` (`subsampling.tex:249`).
- Remark 2 (`subsampling.tex:255-277`, `\label{log_lim}`, `\label{old1}`):
  `tendsto_integral_inv_renewalWalk_alpha_one_of_pos_lower_bound`,
  `tendsto_integral_inv_renewalWalk_alpha_one`, `log_lim_support_counterexample`,
  and `tendsto_log_mul_integral_harmonic_uniform`.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2409_09498

/-! ### 1. Discrete Pareto (Riemann Zeta) Distribution and Tail Asymptotics -/

section DiscreteParetoDistribution

private lemma one_add_ofReal_eq (α : ℝ) : (1 : ℂ) + (α : ℂ) = ((1 + α : ℝ) : ℂ) := by push_cast; rfl

/-- Real Riemann zeta normalizing constant `ζ(1 + α) = Re(riemannZeta (1 + α))` for the discrete
Pareto interarrival distribution. -/
def discreteParetoRealConst (α : ℝ) : ℝ := (riemannZeta (1 + α)).re

lemma discreteParetoRealConst_def (α : ℝ) :
    discreteParetoRealConst α = (riemannZeta (1 + α)).re := by rfl

@[simp, grind =] lemma discreteParetoRealConst_apply (α : ℝ) :
    discreteParetoRealConst α = (riemannZeta (1 + α)).re := by rfl

/-- For `0 < α`, the real `p`-series `∑_{k ≥ 0} (k + 1)^{-(1 + α)}` sums to `ζ(1 + α)`. -/
theorem hasSum_discretePareto_rpow {α : ℝ} (hα : 0 < α) :
    HasSum (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(1 + α))) (discreteParetoRealConst α) := by
  rw [discreteParetoRealConst_def, one_add_ofReal_eq]
  exact TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (by linarith)

/-- Series identity `∑' k : ℕ, (k + 1)^{-(1 + α)} = Re(ζ(1 + α))` for `0 < α`. -/
theorem tsum_discretePareto_rpow {α : ℝ} (hα : 0 < α) :
    (∑' k : ℕ, ((k : ℝ) + 1) ^ (-(1 + α))) = (riemannZeta (1 + α)).re := by
  rw [← discreteParetoRealConst_def]; exact (hasSum_discretePareto_rpow hα).tsum_eq

/-- For `0 < α`, `1 ≤ Re(ζ(1 + α))` and in particular `0 < Re(ζ(1 + α))`. -/
theorem one_le_discreteParetoRealConst {α : ℝ} (hα : 0 < α) : 1 ≤ discreteParetoRealConst α := by
  simpa using le_hasSum (hasSum_discretePareto_rpow hα) 0 fun k _ ↦ by positivity

/-- Positivity `0 < Re(ζ(1 + α))` for `0 < α`. -/
theorem discreteParetoRealConst_pos {α : ℝ} (hα : 0 < α) : 0 < discreteParetoRealConst α :=
  zero_lt_one.trans_le (one_le_discreteParetoRealConst hα)

private lemma riemannZeta_two_re : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
  rw [riemannZeta_two]; norm_cast

/-- Basel specialization `discreteParetoRealConst 1 = π² / 6`. -/
theorem discreteParetoRealConst_one : discreteParetoRealConst 1 = Real.pi ^ 2 / 6 := by
  rw [discreteParetoRealConst_def]; norm_num [riemannZeta_two_re]

/-- Discrete Pareto (Riemann zeta) probability measure on `ℝ` supported on `{1, 2, 3, ...}` with
point masses `P(Δ₁ = k) = ζ(1 + α)⁻¹ k^{-(1 + α)}`, realized canonically as the `ℕ → ℝ` pushforward
of `TauCeti.Probability.zipfMeasure (1 + α)`. -/
def discreteParetoMeasure (α : ℝ) : Measure ℝ :=
  (TauCeti.Probability.zipfMeasure (1 + α)).map (Nat.cast : ℕ → ℝ)

lemma discreteParetoMeasure_def (α : ℝ) :
    discreteParetoMeasure α = (TauCeti.Probability.zipfMeasure (1 + α)).map (Nat.cast : ℕ → ℝ) := by
  rfl

/-- Explicit weighted Dirac-sum representation of `discreteParetoMeasure α` on `{1, 2, 3, ...}`
for `0 < α` (with the `k = 0` term vanishing via `0 ^ (-(1 + α)) = 0`). -/
theorem discreteParetoMeasure_eq_sum_dirac {α : ℝ} (hα : 0 < α) :
    discreteParetoMeasure α = Measure.sum (fun k : ℕ ↦
      ENNReal.ofReal ((riemannZeta (1 + α)).re⁻¹ * (k : ℝ) ^ (-(1 + α))) •
        Measure.dirac (k : ℝ)) := by
  have hs : 1 < 1 + α := by linarith
  rw [discreteParetoMeasure_def, TauCeti.Probability.zipfMeasure_eq_sum_dirac hs,
    Measure.map_sum Measurable.of_discrete.aemeasurable]
  congr 1 with k
  rw [Measure.map_smul _ Measurable.of_discrete.aemeasurable, Measure.map_dirac,
    TauCeti.Probability.zipfWeight_def, TauCeti.Probability.zipfWeightReal_def,
    ← one_add_ofReal_eq, div_eq_inv_mul]

/-- For `0 < α`, `discreteParetoMeasure α` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_discreteParetoMeasure {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (discreteParetoMeasure α) := by
  have := TauCeti.Probability.isProbabilityMeasure_zipfMeasure (by linarith : 1 < 1 + α)
  refine ⟨?_⟩
  rw [discreteParetoMeasure_def, Measure.map_apply Measurable.of_discrete MeasurableSet.univ]; simp

/-- Exact singleton mass `discreteParetoMeasure α {(k : ℝ)} = ofReal (ζ(1 + α)⁻¹ k^{-(1 + α)})`
for `0 < α` and all `k : ℕ` (vanishing at `k = 0`). -/
theorem discreteParetoMeasure_singleton_nat {α : ℝ} (hα : 0 < α) (k : ℕ) :
    discreteParetoMeasure α {(k : ℝ)} =
      ENNReal.ofReal ((riemannZeta (1 + α)).re⁻¹ * (k : ℝ) ^ (-(1 + α))) := by
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' {(k : ℝ)} = {k} := by ext m; simp
  rw [discreteParetoMeasure_def,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), hpre,
    TauCeti.Probability.zipfMeasure_singleton (by linarith : 1 < 1 + α),
    TauCeti.Probability.zipfWeight_def, TauCeti.Probability.zipfWeightReal_def,
    ← one_add_ofReal_eq, div_eq_inv_mul]

/-- Real-valued singleton mass `(discreteParetoMeasure α).real {(k : ℝ)}` for `0 < α`. -/
theorem discreteParetoMeasure_real_singleton_nat {α : ℝ} (hα : 0 < α) (k : ℕ) :
    (discreteParetoMeasure α).real {(k : ℝ)} =
      (riemannZeta (1 + α)).re⁻¹ * (k : ℝ) ^ (-(1 + α)) := by
  have hZ : 0 < (riemannZeta (1 + α)).re := by
    simpa [discreteParetoRealConst_def] using discreteParetoRealConst_pos hα
  rw [measureReal_def, discreteParetoMeasure_singleton_nat hα,
    ENNReal.toReal_ofReal (by positivity)]

/-- `discreteParetoMeasure α` assigns zero mass to `(-∞, 1)`. -/
theorem discreteParetoMeasure_Iio_one (α : ℝ) : discreteParetoMeasure α (Set.Iio 1) = 0 := by
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Set.Iio (1 : ℝ) = {0} := by
    ext m; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast h), fun h ↦ by simp [h]⟩
  rw [discreteParetoMeasure_def, Measure.map_apply Measurable.of_discrete measurableSet_Iio,
    hpre, TauCeti.Probability.zipfMeasure_singleton_zero]

/-- `discreteParetoMeasure α` assigns zero mass to `(-∞, 0]`. -/
theorem discreteParetoMeasure_Iic_zero (α : ℝ) : discreteParetoMeasure α (Set.Iic 0) = 0 :=
  measure_mono_null (fun _ hx ↦ lt_of_le_of_lt hx zero_lt_one) (discreteParetoMeasure_Iio_one α)

private lemma rpow_neg_one_add_bounds {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) ^ (-(1 + α)) ≤ α⁻¹ * ((k : ℝ) ^ (-α) - ((k + 1 : ℕ) : ℝ) ^ (-α)) ∧
      α⁻¹ * ((k : ℝ) ^ (-α) - ((k + 1 : ℕ) : ℝ) ^ (-α)) ≤ (k : ℝ) ^ (-(1 + α)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hzero : (0 : ℝ) ∉ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    rw [Set.uIcc_of_le hkle, Set.mem_Icc]; exact fun h ↦ by linarith [h.1]
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 + α))) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
    (ContinuousOn.rpow_const continuousOn_id fun x hx ↦
      Or.inl fun hx0 ↦ hzero (hx0 ▸ hx)).intervalIntegrable
  have heval : ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (-(1 + α)) =
      α⁻¹ * ((k : ℝ) ^ (-α) - ((k + 1 : ℕ) : ℝ) ^ (-α)) := by
    rw [integral_rpow (Or.inr ⟨by linarith, hzero⟩), show -(1 + α) + 1 = -α by ring]
    field_simp [hα.ne']; ring
  have hlen : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
  rw [← heval]; refine ⟨?_, ?_⟩
  · calc ((k + 1 : ℕ) : ℝ) ^ (-(1 + α))
        = ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ (-(1 + α)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
      _ ≤ ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (-(1 + α)) :=
          intervalIntegral.integral_mono_on hkle intervalIntegrable_const hint fun x hx ↦
            Real.rpow_le_rpow_of_nonpos (hk_pos.trans_le hx.1) hx.2 (by linarith)
  · calc ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (-(1 + α))
        ≤ ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), (k : ℝ) ^ (-(1 + α)) :=
          intervalIntegral.integral_mono_on hkle hint intervalIntegrable_const fun x hx ↦
            Real.rpow_le_rpow_of_nonpos hk_pos hx.1 (by linarith)
      _ = (k : ℝ) ^ (-(1 + α)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]

private lemma hasSum_telescoping_rpow_neg {α : ℝ} (hα : 0 < α) {n : ℕ} (_hn : 1 ≤ n) :
    HasSum (fun m : ℕ ↦ α⁻¹ * (((n + m : ℕ) : ℝ) ^ (-α) - ((n + m + 1 : ℕ) : ℝ) ^ (-α)))
      (α⁻¹ * (n : ℝ) ^ (-α)) := by
  let g : ℕ → ℝ := fun m ↦ α⁻¹ * ((n + m : ℕ) : ℝ) ^ (-α)
  have hg_anti (m : ℕ) : 0 ≤ g m - g (m + 1) := by
    rcases Nat.eq_zero_or_pos (n + m) with _ | hpos
    · omega
    · dsimp only [g]; rw [← mul_sub]
      exact mul_nonneg (inv_nonneg.mpr hα.le) (sub_nonneg.mpr
        (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hpos)
          (by push_cast; linarith) (by linarith)))
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have htop : Tendsto (fun m : ℕ ↦ ((n + m : ℕ) : ℝ)) atTop atTop :=
      (tendsto_atTop_add_const_left atTop (n : ℝ) tendsto_natCast_atTop_atTop).congr
        fun _ ↦ by push_cast; rfl
    simpa [g, mul_zero] using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hα).comp htop)
  have hg_sum : HasSum (fun m : ℕ ↦ g m - g (m + 1)) (g 0) := by
    refine (hasSum_iff_tendsto_nat_of_nonneg hg_anti (g 0)).mpr ?_
    simp_rw [Finset.sum_range_sub' g]; simpa using tendsto_const_nhds.sub hg_lim
  have hg0 : g 0 = α⁻¹ * (n : ℝ) ^ (-α) := by simp [g]
  rw [← hg0]; exact hg_sum.congr_fun fun m ↦ by dsimp only [g]; rw [← mul_sub, Nat.add_assoc]

private lemma discreteParetoMeasure_real_Ioi_bounds {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    (α * (riemannZeta (1 + α)).re)⁻¹ * ((n + 1 : ℕ) : ℝ) ^ (-α) ≤
        (discreteParetoMeasure α).real (Set.Ioi (n : ℝ)) ∧
      (discreteParetoMeasure α).real (Set.Ioi (n : ℝ)) ≤
        (α * (riemannZeta (1 + α)).re)⁻¹ * (n : ℝ) ^ (-α) := by
  have hs : 1 < 1 + α := by linarith
  have hZ : 0 < (riemannZeta (1 + α)).re := by
    simpa [discreteParetoRealConst_def] using discreteParetoRealConst_pos hα
  let _ := TauCeti.Probability.isProbabilityMeasure_zipfMeasure hs
  let _ := isProbabilityMeasure_discreteParetoMeasure hα
  let w : ℕ → ℝ := fun m ↦ (riemannZeta (1 + α)).re⁻¹ * ((m + 1 : ℕ) : ℝ) ^ (-(1 + α))
  have htail_eq : (discreteParetoMeasure α).real (Set.Ioi (n : ℝ)) =
      1 - ∑ m ∈ Finset.range n, w m := by
    rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
      discreteParetoMeasure_def,
      TauCeti.Probability.cdf_map_cast_zipfMeasure hs (Nat.cast_nonneg n), Nat.floor_natCast]
    congr 1; rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ']
    simp only [Nat.cast_zero, Real.zero_rpow (by linarith : -(1 + α) ≠ 0), zero_div, add_zero]
    exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [w]; rw [← one_add_ofReal_eq, div_eq_inv_mul]
  have hfull : HasSum w ((1 - ∑ m ∈ Finset.range n, w m) + ∑ m ∈ Finset.range n, w m) := by
    rw [sub_add_cancel]
    simpa [w, discreteParetoRealConst_def, inv_mul_cancel₀ hZ.ne'] using
      (hasSum_discretePareto_rpow hα).mul_left (riemannZeta (1 + α)).re⁻¹
  have hshift' : HasSum
      (fun m : ℕ ↦ (riemannZeta (1 + α)).re⁻¹ * ((n + 1 + m : ℕ) : ℝ) ^ (-(1 + α)))
      ((discreteParetoMeasure α).real (Set.Ioi (n : ℝ))) := by
    have hshift : HasSum (fun m : ℕ ↦ w (n + m))
        ((discreteParetoMeasure α).real (Set.Ioi (n : ℝ))) := by
      rw [htail_eq]; simpa [Nat.add_comm] using (hasSum_nat_add_iff (f := w) n).mpr hfull
    exact hshift.congr_fun fun m ↦ by dsimp only [w]; congr 3; omega
  have htel0 := (hasSum_telescoping_rpow_neg hα hn).mul_left (riemannZeta (1 + α)).re⁻¹
  have htel1 :=
    (hasSum_telescoping_rpow_neg hα (by omega : 1 ≤ n + 1)).mul_left (riemannZeta (1 + α)).re⁻¹
  rw [mul_inv_rev, mul_comm (riemannZeta (1 + α)).re⁻¹ α⁻¹]; refine ⟨?_, ?_⟩
  · rw [mul_comm α⁻¹, mul_assoc]
    refine hasSum_le (fun m ↦ mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hZ.le)) htel1 hshift'
    simpa [Nat.add_assoc, Nat.add_comm 1 m] using
      (rpow_neg_one_add_bounds hα (k := n + 1 + m) (by omega)).2
  · rw [mul_comm α⁻¹, mul_assoc]
    refine hasSum_le (fun m ↦ mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hZ.le)) hshift' htel0
    simpa [Nat.add_assoc, Nat.add_comm 1 m] using
      (rpow_neg_one_add_bounds hα (k := n + m) (by omega)).1

/-- Strict-tail asymptotic `n^α P(Δ₁ > n) → (α ζ(1 + α))⁻¹` via sum-integral comparison. -/
theorem tendsto_discretePareto_tail_Ioi_mul_rpow {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α * (discreteParetoMeasure α).real (Set.Ioi (n : ℝ)))
      atTop (𝓝 ((α * (riemannZeta (1 + α)).re)⁻¹)) := by
  have hrat : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ)⁻¹) ^ (-α)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 (-α) (Or.inl one_ne_zero)).tendsto.comp h1
  have hlow : Tendsto (fun n : ℕ ↦ (α * (riemannZeta (1 + α)).re)⁻¹ * (1 + (n : ℝ)⁻¹) ^ (-α))
      atTop (𝓝 ((α * (riemannZeta (1 + α)).re)⁻¹)) := by simpa using tendsto_const_nhds.mul hrat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmul := mul_le_mul_of_nonneg_left (discreteParetoMeasure_real_Ioi_bounds hα hn).1
      (Real.rpow_nonneg hn0.le α)
    have hn1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) * (1 + (n : ℝ)⁻¹) := by push_cast; field_simp [hn0.ne']
    have heq : (n : ℝ) ^ α * ((α * (riemannZeta (1 + α)).re)⁻¹ * ((n + 1 : ℕ) : ℝ) ^ (-α)) =
        (α * (riemannZeta (1 + α)).re)⁻¹ * (1 + (n : ℝ)⁻¹) ^ (-α) := by
      rw [hn1, Real.mul_rpow hn0.le (by positivity), ← mul_assoc, mul_comm ((n : ℝ) ^ α),
        mul_assoc, ← mul_assoc ((n : ℝ) ^ α), ← Real.rpow_add hn0, add_neg_cancel,
        Real.rpow_zero, one_mul]
    rwa [← heq]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmul := mul_le_mul_of_nonneg_left (discreteParetoMeasure_real_Ioi_bounds hα hn).2
      (Real.rpow_nonneg hn0.le α)
    have heq : (n : ℝ) ^ α * ((α * (riemannZeta (1 + α)).re)⁻¹ * (n : ℝ) ^ (-α)) =
        (α * (riemannZeta (1 + α)).re)⁻¹ := by
      rw [← mul_assoc, mul_comm ((n : ℝ) ^ α), mul_assoc, ← Real.rpow_add hn0,
        add_neg_cancel, Real.rpow_zero, mul_one]
    rwa [heq] at hmul

/-- Weak-tail asymptotic `n^α P(Δ₁ ≥ n) → (α ζ(1 + α))⁻¹`. -/
theorem tendsto_discretePareto_tail_mul_rpow {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α * (discreteParetoMeasure α).real (Set.Ici (n : ℝ)))
      atTop (𝓝 ((α * (riemannZeta (1 + α)).re)⁻¹)) := by
  let _ := isProbabilityMeasure_discreteParetoMeasure hα
  have hpt : Tendsto (fun n : ℕ ↦ (riemannZeta (1 + α)).re⁻¹ * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [mul_zero] using
      tendsto_const_nhds.mul ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop)
  have hsum := hpt.add (tendsto_discretePareto_tail_Ioi_mul_rpow hα)
  rw [zero_add] at hsum; refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsplit : (discreteParetoMeasure α).real (Set.Ici (n : ℝ)) =
      (discreteParetoMeasure α).real {(n : ℝ)} +
        (discreteParetoMeasure α).real (Set.Ioi (n : ℝ)) := by
    rw [← Set.Ioi_union_left, measureReal_union
      (Set.disjoint_singleton_right.mpr Set.self_notMem_Ioi) (measurableSet_singleton _), add_comm]
  change (riemannZeta (1 + α)).re⁻¹ * (n : ℝ)⁻¹ +
      (n : ℝ) ^ α * (discreteParetoMeasure α).real (Set.Ioi (n : ℝ)) =
    (n : ℝ) ^ α * (discreteParetoMeasure α).real (Set.Ici (n : ℝ))
  rw [hsplit, mul_add, discreteParetoMeasure_real_singleton_nat hα]; congr 1
  rw [← mul_assoc, mul_comm ((n : ℝ) ^ α), mul_assoc, ← Real.rpow_add hn0,
    show α + -(1 + α) = -1 by ring, Real.rpow_neg_one]

/-- Real-argument tail factor limit `tailFactor (discreteParetoMeasure α) α x → (α ζ(1 + α))⁻¹`
as `x → ∞` for `0 < α`. -/
theorem tendsto_tailFactor_discretePareto {α : ℝ} (hα : 0 < α) :
    Tendsto (tailFactor (discreteParetoMeasure α) α)
      atTop (𝓝 ((α * (riemannZeta (1 + α)).re)⁻¹)) := by
  have hceil_top : Tendsto (fun x : ℝ ↦ ⌈x⌉₊) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun x hx ↦ by exact_mod_cast hx.trans (Nat.le_ceil x)⟩
  have hseq := (tendsto_discretePareto_tail_mul_rpow hα).comp hceil_top
  have hrat : Tendsto (fun x : ℝ ↦ (x / (⌈x⌉₊ : ℝ)) ^ α) atTop (𝓝 1) := by
    have hlow_lim : Tendsto (fun x : ℝ ↦ (1 : ℝ) - (⌈x⌉₊ : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).comp hceil_top)
    have h1 : Tendsto (fun x : ℝ ↦ x / (⌈x⌉₊ : ℝ)) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        have hc0 : (0 : ℝ) < ⌈x⌉₊ := (zero_lt_one.trans hx).trans_le (Nat.le_ceil x)
        have hdiv := div_le_div_of_nonneg_right
          (by linarith [Nat.ceil_lt_add_one (zero_lt_one.trans hx).le] : (⌈x⌉₊ : ℝ) - 1 ≤ x) hc0.le
        rwa [sub_div, div_self hc0.ne', one_div] at hdiv
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
        exact (div_le_one ((zero_lt_one.trans hx).trans_le (Nat.le_ceil x))).mpr (Nat.le_ceil x)
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).tendsto.comp h1
  have hmul := hrat.mul hseq; rw [one_mul] at hmul; refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hc0 : (0 : ℝ) < ⌈x⌉₊ := hx0.trans_le (Nat.le_ceil x)
  have hpre_eq : (Nat.cast : ℕ → ℝ) ⁻¹' Set.Ici x = (Nat.cast : ℕ → ℝ) ⁻¹' Set.Ici (⌈x⌉₊ : ℝ) := by
    ext m; simp only [Set.mem_preimage, Set.mem_Ici, Nat.ceil_le, Nat.cast_le]
  have hm_eq : (discreteParetoMeasure α).real (Set.Ici x) =
      (discreteParetoMeasure α).real (Set.Ici (⌈x⌉₊ : ℝ)) := by
    simp only [measureReal_def, discreteParetoMeasure_def,
      Measure.map_apply Measurable.of_discrete measurableSet_Ici, hpre_eq]
  change (x / (⌈x⌉₊ : ℝ)) ^ α * ((⌈x⌉₊ : ℝ) ^ α *
      (discreteParetoMeasure α).real (Set.Ici (⌈x⌉₊ : ℝ))) =
    (if 1 ≤ x then x ^ α * (discreteParetoMeasure α).real (Set.Ici x) else 1)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, hm_eq, Real.div_rpow hx0.le hc0.le]
  field_simp [(Real.rpow_pos_of_pos hc0 α).ne']

/-- Heavy-tail verification for `discreteParetoMeasure α` (`0 < α ≤ 1`). -/
theorem hasHeavyTail_discreteParetoMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    HasHeavyTail (discreteParetoMeasure α) α (tailFactor (discreteParetoMeasure α) α) := by
  have hZ : 0 < (riemannZeta (1 + α)).re := by
    simpa [discreteParetoRealConst_def] using discreteParetoRealConst_pos hα0
  have hc_pos : 0 < (α * (riemannZeta (1 + α)).re)⁻¹ := inv_pos.mpr (mul_pos hα0 hZ)
  have hlim := tendsto_tailFactor_discretePareto hα0
  have hsv : Asymptotics.IsSlowlyVarying (tailFactor (discreteParetoMeasure α) α) := by
    rw [isSlowlyVarying_iff]; refine ⟨hlim.eventually (lt_mem_nhds hc_pos), fun c hc ↦ ?_⟩
    have hdiv := (hlim.comp (tendsto_id.const_mul_atTop' hc)).div hlim hc_pos.ne'
    rwa [div_self hc_pos.ne'] at hdiv
  rw [hasHeavyTail_iff]
  refine ⟨isProbabilityMeasure_discreteParetoMeasure hα0, discreteParetoMeasure_Iic_zero α,
    hα0, hα1, hsv, fun x hx ↦ ?_⟩
  change (discreteParetoMeasure α).real (Set.Ici x) =
    x ^ (-α) * (if 1 ≤ x then x ^ α * (discreteParetoMeasure α).real (Set.Ici x) else 1)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, ← mul_assoc,
    ← Real.rpow_add (zero_lt_one.trans_le hx), neg_add_cancel, Real.rpow_zero, one_mul]

/-- Exact first-moment criterion for `discreteParetoMeasure α` (`0 < α`): `𝔼[Δ₁] < ∞ ↔ 1 < α`. -/
theorem integrable_id_discreteParetoMeasure_iff {α : ℝ} (hα : 0 < α) :
    Integrable id (discreteParetoMeasure α) ↔ 1 < α := by
  rw [discreteParetoMeasure_def,
    TauCeti.Probability.integrable_id_map_cast_zipfMeasure_iff (by linarith)]
  constructor <;> intro h <;> linarith

/-- Infinite first moment `¬ Integrable id (discreteParetoMeasure α)` for `0 < α ≤ 1`. -/
theorem not_integrable_id_discreteParetoMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ¬ Integrable id (discreteParetoMeasure α) := by
  rw [integrable_id_discreteParetoMeasure_iff hα0]; exact not_lt.mpr hα1

end DiscreteParetoDistribution

/-! ### 2. Discrete Pareto Quantile Asymptotics and Coefficient Counterexamples -/

section DiscreteParetoQuantiles

/-- Exact quantile asymptotic `b_h / h^{1/α} → (α ζ(1 + α))^{-1/α}` for `discreteParetoMeasure α`
(`0 < α ≤ 1`). -/
theorem tendsto_renewalQuantile_discretePareto_div_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fun h : ℕ ↦ renewalQuantile (discreteParetoMeasure α) h / (h : ℝ) ^ (1 / α))
      atTop (𝓝 ((α * (riemannZeta (1 + α)).re) ^ (-(1 / α)))) := by
  have hht := hasHeavyTail_discreteParetoMeasure hα0 hα1
  have hZ : 0 < (riemannZeta (1 + α)).re := by
    simpa [discreteParetoRealConst_def] using discreteParetoRealConst_pos hα0
  have hc_pos : 0 < α * (riemannZeta (1 + α)).re := mul_pos hα0 hZ
  have hdiv := hht.tendsto_natCast_mul_rpow_neg_mul_ell_renewalQuantile.div
    ((tendsto_tailFactor_discretePareto hα0).comp hht.tendsto_renewalQuantile_atTop)
    (inv_ne_zero hc_pos.ne')
  rw [one_div, inv_inv] at hdiv
  have hrpow := (Real.continuousAt_rpow_const _ (-(1 / α)) (Or.inl hc_pos.ne')).tendsto.comp hdiv
  simp only [Function.comp_def] at hrpow
  obtain ⟨n₀, _, hn₀⟩ := hht.exists_one_lt_renewalQuantile
  refine hrpow.congr' ?_; filter_upwards [eventually_ge_atTop n₀] with h hh
  obtain ⟨hbh1, hℓ_pos, _⟩ := hn₀ h hh
  have hbh0 : 0 < renewalQuantile (discreteParetoMeasure α) h := zero_lt_one.trans hbh1
  have hh0 : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  dsimp only [Pi.div_apply]
  rw [mul_div_cancel_right₀ _ hℓ_pos.ne',
    Real.mul_rpow hh0.le (Real.rpow_nonneg hbh0.le (-α)), ← Real.rpow_mul hbh0.le,
    show (-α) * (-(1 / α)) = 1 by field_simp [hα0.ne'],
    Real.rpow_one, Real.rpow_neg hh0.le, inv_mul_eq_div]

/-- Basel quantile specialization at `α = 1`: `b_h / h → 6 / π²`. -/
theorem tendsto_renewalQuantile_discretePareto_one_div :
    Tendsto (fun h : ℕ ↦ renewalQuantile (discreteParetoMeasure 1) h / (h : ℝ))
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  have h := tendsto_renewalQuantile_discretePareto_div_rpow (α := 1) zero_lt_one le_rfl
  have hrhs : ((1 : ℝ) * (riemannZeta (1 + (1 : ℝ))).re) ^ (-(1 / (1 : ℝ))) = 6 / Real.pi ^ 2 := by
    rw [one_mul, show (1 : ℂ) + ((1 : ℝ) : ℂ) = 2 by norm_num, riemannZeta_two_re,
      div_self one_ne_zero, Real.rpow_neg_one, inv_div]
  rw [hrhs] at h; exact h.congr fun _ ↦ by rw [div_self one_ne_zero, Real.rpow_one]

private lemma tendsto_logSlowVar_div_log_discretePareto_one :
    Tendsto (fun x : ℝ ↦ logSlowVar (tailFactor (discreteParetoMeasure 1) 1) x / Real.log x)
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  let μ := discreteParetoMeasure 1
  let ℓ := tailFactor μ 1
  let _ := isProbabilityMeasure_discreteParetoMeasure (α := 1) zero_lt_one
  let c : ℝ := 6 / Real.pi ^ 2
  have hℓ_lim : Tendsto ℓ atTop (𝓝 c) := by
    have h := tendsto_tailFactor_discretePareto (α := 1) zero_lt_one
    rwa [one_mul, show (1 : ℂ) + ((1 : ℝ) : ℂ) = 2 by norm_num, riemannZeta_two_re, inv_div] at h
  have hg_anti : Antitone (fun t : ℝ ↦ μ.real (Set.Ici t)) :=
    fun _ _ huv ↦ measureReal_mono (Set.Ici_subset_Ici.mpr huv)
  have h_int {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun t : ℝ ↦ ℓ t / t) volume a b := by
    refine (hg_anti.intervalIntegrable (μ := volume)).congr fun t ht ↦ ?_
    rw [Set.uIoc_of_le hab] at ht; have ht1 : 1 ≤ t := ha.trans ht.1.le
    change μ.real (Set.Ici t) = (if 1 ≤ t then t ^ (1 : ℝ) * μ.real (Set.Ici t) else 1) / t
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht1 h, Real.rpow_one,
      mul_div_cancel_left₀ _ (zero_lt_one.trans_le ht1).ne']
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hℓ_lim.eventually (Metric.ball_mem_nhds c (half_pos hε)))
  let M : ℝ := max 2 M₀
  have hM1 : 1 ≤ M := by linarith [le_max_left (2 : ℝ) M₀]
  have hM_pos : 0 < M := by linarith
  let I_M : ℝ := ∫ t in (1 : ℝ)..M, ℓ t / t
  let B : ℝ := |I_M - c * Real.log M|
  refine ⟨max (M + 1) (Real.exp (2 * B / ε + 1)), fun x hx ↦ ?_⟩
  have hxM : M < x := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans hx)
  have hx0 : 0 < x := hM_pos.trans hxM
  have hlog_pos : 0 < Real.log x := Real.log_pos (lt_of_le_of_lt hM1 hxM)
  have hlog_ge : 2 * B / ε + 1 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hx)
  have hzero_Mx : (0 : ℝ) ∉ Set.uIcc M x := by
    rw [Set.uIcc_of_le hxM.le, Set.mem_Icc]; exact fun h ↦ by linarith [h.1]
  have h1_int : IntervalIntegrable (fun t : ℝ ↦ 1 / t) volume M x :=
    (ContinuousOn.div continuousOn_const continuousOn_id
      fun t ht ht0 ↦ hzero_Mx (ht0 ▸ ht)).intervalIntegrable
  have hconst_int (k : ℝ) : IntervalIntegrable (fun t : ℝ ↦ k / t) volume M x := by
    simpa [div_eq_mul_inv, mul_comm k] using h1_int.const_mul k
  have hconst_eval (k : ℝ) : ∫ t in M..x, k / t = k * (Real.log x - Real.log M) := by
    rw [show (fun t : ℝ ↦ k / t) = fun t ↦ k * (1 / t) by ext t; ring,
      intervalIntegral.integral_const_mul, integral_one_div hzero_Mx,
      Real.log_div hx0.ne' hM_pos.ne']
  have hrem_int : IntervalIntegrable (fun t : ℝ ↦ (ℓ t - c) / t) volume M x := by
    rw [show (fun t : ℝ ↦ (ℓ t - c) / t) = fun t ↦ ℓ t / t - c / t by ext t; ring]
    exact (h_int hM1 hxM.le).sub (hconst_int c)
  have hrem_le : |∫ t in M..x, (ℓ t - c) / t| ≤ (ε / 2) * Real.log x := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs
      (μ := volume) (f := fun t ↦ (ℓ t - c) / t) hxM.le
    have h2 : ∫ t in M..x, |(ℓ t - c) / t| ≤ ∫ t in M..x, (ε / 2) / t := by
      refine intervalIntegral.integral_mono_on hxM.le hrem_int.abs (hconst_int (ε / 2))
        fun t ht ↦ ?_
      have ht_pos : 0 < t := hM_pos.trans_le ht.1
      have hball := hM₀ t ((le_max_right 2 M₀).trans ht.1)
      rw [Real.dist_eq] at hball; rw [abs_div, abs_of_pos ht_pos]
      exact div_le_div_of_nonneg_right hball.le ht_pos.le
    linarith [h1, h2, hconst_eval (ε / 2), mul_nonneg (half_pos hε).le (Real.log_nonneg hM1)]
  have hdiff_id : logSlowVar ℓ x - c * Real.log x =
      (I_M - c * Real.log M) + ∫ t in M..x, (ℓ t - c) / t := by
    have hsplit : logSlowVar ℓ x = I_M + ∫ t in M..x, ℓ t / t := by
      rw [logSlowVar_def]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (h_int le_rfl hM1) (h_int hM1 hxM.le)).symm
    rw [hsplit, show (fun t : ℝ ↦ (ℓ t - c) / t) = fun t ↦ ℓ t / t - c / t by ext t; ring,
      intervalIntegral.integral_sub (h_int hM1 hxM.le) (hconst_int c), hconst_eval c]; ring
  have hnum_le : |logSlowVar ℓ x - c * Real.log x| ≤ B + (ε / 2) * Real.log x := by
    rw [hdiff_id]
    linarith [abs_add_le (I_M - c * Real.log M) (∫ t in M..x, (ℓ t - c) / t), hrem_le]
  have hB_div : B / Real.log x < ε / 2 := by
    rw [div_lt_iff₀ hlog_pos]
    have hmul := mul_le_mul_of_nonneg_left hlog_ge (half_pos hε).le
    linarith [show (ε / 2) * (2 * B / ε + 1) = B + ε / 2 by field_simp [hε.ne']]
  rw [Real.dist_eq, show logSlowVar ℓ x / Real.log x - c =
      (logSlowVar ℓ x - c * Real.log x) / Real.log x by field_simp [hlog_pos.ne'],
    abs_div, abs_of_pos hlog_pos]
  have hdiv_le := div_le_div_of_nonneg_right hnum_le hlog_pos.le
  rw [add_div, mul_div_cancel_right₀ _ hlog_pos.ne'] at hdiv_le; linarith

/-- Integrated slow-variation ratio `ℓ*(b_h) / (ℓ(b_h) * log h) → 1` at `α = 1` for
`discreteParetoMeasure 1`. -/
theorem tendsto_logSlowVar_div_ell_discretePareto_one :
    Tendsto (fun h : ℕ ↦
      logSlowVar (tailFactor (discreteParetoMeasure 1) 1)
        (renewalQuantile (discreteParetoMeasure 1) h) /
          (tailFactor (discreteParetoMeasure 1) 1 (renewalQuantile (discreteParetoMeasure 1) h) *
            Real.log (h : ℝ))) atTop (𝓝 1) := by
  let μ := discreteParetoMeasure 1
  let ℓ := tailFactor μ 1
  let c : ℝ := 6 / Real.pi ^ 2
  have hc_pos : 0 < c := by positivity
  have hht := hasHeavyTail_discreteParetoMeasure (α := 1) zero_lt_one le_rfl
  have hb_top := hht.tendsto_renewalQuantile_atTop
  have h1 := tendsto_logSlowVar_div_log_discretePareto_one.comp hb_top
  have hℓ_b : Tendsto (fun h : ℕ ↦ ℓ (renewalQuantile μ h)) atTop (𝓝 c) := by
    have h := (tendsto_tailFactor_discretePareto (α := 1) zero_lt_one).comp hb_top
    rwa [one_mul, show (1 : ℂ) + ((1 : ℝ) : ℂ) = 2 by norm_num, riemannZeta_two_re, inv_div] at h
  obtain ⟨n₀, _, hn₀⟩ := hht.exists_one_lt_renewalQuantile
  have hlog_rat : Tendsto
      (fun h : ℕ ↦ Real.log (renewalQuantile μ h) / Real.log (h : ℝ)) atTop (𝓝 1) := by
    have hrem := (((Real.continuousAt_log hc_pos.ne').tendsto.comp
      tendsto_renewalQuantile_discretePareto_one_div).div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).add (tendsto_const_nhds (x := 1))
    rw [zero_add] at hrem; refine hrem.congr' ?_
    filter_upwards [eventually_ge_atTop (max 2 n₀)] with h hh
    have hh2 : 2 ≤ h := (le_max_left 2 n₀).trans hh
    have hbh0 : 0 < renewalQuantile μ h :=
      zero_lt_one.trans (hn₀ h ((le_max_right 2 n₀).trans hh)).1
    have hh0 : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
    have hlog_ne : Real.log (h : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < h))).ne'
    change Real.log (renewalQuantile μ h / (h : ℝ)) / Real.log (h : ℝ) + 1 =
      Real.log (renewalQuantile μ h) / Real.log (h : ℝ)
    rw [Real.log_div hbh0.ne' hh0.ne']; field_simp [hlog_ne]; ring
  have hcomb := (h1.mul hlog_rat).div hℓ_b hc_pos.ne'
  rw [mul_one, div_self hc_pos.ne'] at hcomb; refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (max 2 n₀)] with h hh
  have _hh2 : 2 ≤ h := (le_max_left 2 n₀).trans hh
  obtain ⟨hbh1, hℓ_pos, _⟩ := hn₀ h ((le_max_right 2 n₀).trans hh)
  have hlog_b_ne : Real.log (renewalQuantile μ h) ≠ 0 := (Real.log_pos hbh1).ne'
  have hlog_h_ne : Real.log (h : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < h))).ne'
  change ((logSlowVar ℓ (renewalQuantile μ h) / Real.log (renewalQuantile μ h)) *
      (Real.log (renewalQuantile μ h) / Real.log (h : ℝ))) / ℓ (renewalQuantile μ h) =
    logSlowVar ℓ (renewalQuantile μ h) / (ℓ (renewalQuantile μ h) * Real.log (h : ℝ))
  field_simp [hlog_b_ne, hlog_h_ne, hℓ_pos.ne']

private lemma iIndepFun_comp_measurePreserving_poly {Ω Ω' ι β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace β] {P : Measure Ω} {P' : Measure Ω'} {f : ι → Ω' → β}
    {proj : Ω → Ω'} (hf : iIndepFun f P') (hf_meas : ∀ i, Measurable (f i))
    (hproj : MeasurePreserving proj P P') :
    iIndepFun (fun i ω ↦ f i (proj ω)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s E hE
  have hms := Finset.measurableSet_biInter s fun i hi ↦ (hE i hi).preimage (hf_meas i)
  rw [show (⋂ i ∈ s, (fun ω ↦ f i (proj ω)) ⁻¹' E i) = proj ⁻¹' (⋂ i ∈ s, f i ⁻¹' E i) by
      ext ω; simp, ← Measure.map_apply hproj.measurable hms, hproj.map_eq,
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hf) s hE]
  exact Finset.prod_congr rfl fun i hi ↦ by
    rw [show (fun ω ↦ f i (proj ω)) ⁻¹' E i = proj ⁻¹' (f i ⁻¹' E i) from rfl,
      ← Measure.map_apply hproj.measurable ((hE i hi).preimage (hf_meas i)), hproj.map_eq]

/-- Remark 1 (`subsampling.tex:239`): for `0 < d < 1 / 2` and `0 < α`, the sampled memory
parameter `d_Y = (2 * d + α - 1) / (2 * α)` satisfies `2 * d_Y - 1 = (2 * d - 1) / α`,
`d_Y < 1 / 2`, `0 < d_Y ↔ 1 - 2 * d < α`, `d_Y < d` for `α < 1`, and `d_Y = d` for `α = 1`. -/
theorem remark1_memory_parameter {d α : ℝ} (_hd0 : 0 < d) (hd1 : d < 1 / 2) (hα0 : 0 < α) :
    let d_Y : ℝ := (2 * d + α - 1) / (2 * α)
    2 * d_Y - 1 = (2 * d - 1) / α ∧ d_Y < 1 / 2 ∧ (0 < d_Y ↔ 1 - 2 * d < α) ∧
      (α < 1 → d_Y < d) ∧ (α = 1 → d_Y = d) := by
  intro d_Y
  have hexp : 2 * d_Y - 1 = (2 * d - 1) / α := by dsimp only [d_Y]; field_simp [hα0.ne']; ring
  refine ⟨hexp, by linarith [hexp ▸ div_neg_of_neg_of_pos (by linarith : 2 * d - 1 < 0) hα0],
    ?_, fun hα1 ↦ ?_, fun hα1 ↦ ?_⟩
  · dsimp only [d_Y]; rw [div_pos_iff_of_pos_right (by positivity)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · dsimp only [d_Y]; rw [div_lt_iff₀ (by positivity)]
    linarith [mul_pos (by linarith : 0 < 1 - 2 * d) (by linarith : 0 < 1 - α)]
  · subst hα1; dsimp only [d_Y]; ring

/-- Remark 1 (`subsampling.tex:247-249`): discrete Pareto (`0 < α < 1`) sampled autocovariance
asymptotic `σ_Y(h) / h^{(2d - 1) / α} →
C_tilde * (Γ(1 - α) / (α ζ(1 + α)))^{(2d - 1) / α} * Γ((1 - 2d) / α) / (α Γ(1 - 2d))`. -/
theorem tendsto_sampledDiscAutocov_discretePareto_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X P)
    {d C_tilde : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) (hC : 0 < C_tilde)
    (hasymp : Tendsto (fun h : ℕ ↦ autocovariance X P (h : ℤ) / (h : ℝ) ^ (2 * d - 1))
      atTop (𝓝 C_tilde))
    {τ : ℕ → Ω → ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hindep : iIndepFun τ P)
    (hτ_meas : ∀ i, Measurable (τ i)) (hτ_ident : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    (hlaw : HasLaw (fun ω ↦ (τ 0 ω : ℝ)) (discreteParetoMeasure α) P) :
    Tendsto (fun h : ℕ ↦ sampledDiscAutocov P (autocovariance X P) τ h /
        (h : ℝ) ^ ((2 * d - 1) / α))
      atTop (𝓝 (C_tilde *
        (Real.Gamma (1 - α) / (α * (riemannZeta (1 + α)).re)) ^ ((2 * d - 1) / α) *
        (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d))))) := by
  let μ := P.map (fun ω ↦ (τ 0 ω : ℝ))
  have hμ_eq : μ = discreteParetoMeasure α := hlaw.map_eq
  have hht : HasHeavyTail μ α (tailFactor (discreteParetoMeasure α) α) := by
    rw [hμ_eq]; exact hasHeavyTail_discreteParetoMeasure hα0 hα1.le
  have hprop1 : Tendsto (fun h : ℕ ↦ sampledDiscAutocov P (autocovariance X P) τ h /
      renewalQuantile μ h ^ (2 * d - 1)) atTop
      (𝓝 (C_tilde * Real.Gamma (1 - α) ^ ((2 * d - 1) / α) *
        (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d))))) :=
    tendsto_sampledDiscAutocov_of_lt_one hX hd0 hd1 hC hasymp hindep hτ_meas hτ_ident hht hα1
  have hZ : 0 < (riemannZeta (1 + α)).re := by
    simpa [discreteParetoRealConst_def] using discreteParetoRealConst_pos hα0
  have hc_pos : 0 < α * (riemannZeta (1 + α)).re := mul_pos hα0 hZ
  have hq := tendsto_renewalQuantile_discretePareto_div_rpow hα0 hα1.le
  rw [← hμ_eq] at hq
  have hq_pow : Tendsto (fun h : ℕ ↦ (renewalQuantile μ h / (h : ℝ) ^ (1 / α)) ^ (2 * d - 1))
      atTop (𝓝 (((α * (riemannZeta (1 + α)).re) ^ (-(1 / α))) ^ (2 * d - 1))) :=
    (Real.continuousAt_rpow_const _ (2 * d - 1)
      (Or.inl (Real.rpow_pos_of_pos hc_pos _).ne')).tendsto.comp hq
  have hmul := hprop1.mul hq_pow
  have hΓ_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hlim_eq : C_tilde * Real.Gamma (1 - α) ^ ((2 * d - 1) / α) *
        (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d))) *
        ((α * (riemannZeta (1 + α)).re) ^ (-(1 / α))) ^ (2 * d - 1) =
      C_tilde * (Real.Gamma (1 - α) / (α * (riemannZeta (1 + α)).re)) ^ ((2 * d - 1) / α) *
        (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d))) := by
    rw [← Real.rpow_mul hc_pos.le, show -(1 / α) * (2 * d - 1) = -((2 * d - 1) / α) by ring,
      Real.div_rpow hΓ_pos.le hc_pos.le, Real.rpow_neg hc_pos.le]
    ring
  rw [hlim_eq] at hmul
  obtain ⟨n₀, _, hn₀⟩ := hht.exists_one_lt_renewalQuantile
  refine hmul.congr' ((eventually_ge_atTop (max 1 n₀)).mono fun h hh ↦ ?_)
  have hh1 : 1 ≤ h := (le_max_left 1 n₀).trans hh
  have hn₀h : n₀ ≤ h := (le_max_right 1 n₀).trans hh
  have hbh_pos : 0 < renewalQuantile μ h := zero_lt_one.trans (hn₀ h hn₀h).1
  have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr hh1
  have hha_pos : 0 < (h : ℝ) ^ (1 / α) := Real.rpow_pos_of_pos hh_pos _
  dsimp only [Pi.mul_apply]
  rw [Real.div_rpow hbh_pos.le hha_pos.le, ← Real.rpow_mul hh_pos.le, one_div_mul_eq_div]
  field_simp [(Real.rpow_pos_of_pos hbh_pos _).ne', (Real.rpow_pos_of_pos hh_pos _).ne']

/-- Remark 1 (`subsampling.tex:250`): discrete Pareto (`α = 1`) sampled autocovariance asymptotic
`σ_Y(h) / (h^{2d - 1} * (log h)^{2d - 1}) → C_tilde * (6 / π²)^{2d - 1}`. -/
theorem tendsto_sampledDiscAutocov_discretePareto_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X P)
    {d C_tilde : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) (hC : 0 < C_tilde)
    (hasymp : Tendsto (fun h : ℕ ↦ autocovariance X P (h : ℤ) / (h : ℝ) ^ (2 * d - 1))
      atTop (𝓝 C_tilde))
    {τ : ℕ → Ω → ℕ} (hindep : iIndepFun τ P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτ_ident : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    (hlaw : HasLaw (fun ω ↦ (τ 0 ω : ℝ)) (discreteParetoMeasure 1) P) :
    Tendsto (fun h : ℕ ↦ sampledDiscAutocov P (autocovariance X P) τ h /
        ((h : ℝ) ^ (2 * d - 1) * (Real.log (h : ℝ)) ^ (2 * d - 1)))
      atTop (𝓝 (C_tilde * (6 / Real.pi ^ 2) ^ (2 * d - 1))) := by
  let μ := P.map (fun ω ↦ (τ 0 ω : ℝ))
  let ℓ := tailFactor (discreteParetoMeasure 1) 1
  have hμ_eq : μ = discreteParetoMeasure 1 := hlaw.map_eq
  have hht : HasHeavyTail μ 1 ℓ := hμ_eq ▸ hasHeavyTail_discreteParetoMeasure zero_lt_one le_rfl
  have hnot : ¬ Integrable id μ := by
    rw [hμ_eq]; exact not_integrable_id_discreteParetoMeasure zero_lt_one le_rfl
  have hprop1 : Tendsto (fun h : ℕ ↦ sampledDiscAutocov P (autocovariance X P) τ h /
      (renewalQuantile μ h * (logSlowVar ℓ (renewalQuantile μ h) /
        ℓ (renewalQuantile μ h))) ^ (2 * d - 1)) atTop (𝓝 C_tilde) :=
    tendsto_sampledDiscAutocov_alpha_one hX hd0 hd1 hC hasymp hindep hτ_meas hτ_ident hht hnot
  have hc_pos : 0 < (6 / Real.pi ^ 2 : ℝ) := by positivity
  have hq := tendsto_renewalQuantile_discretePareto_one_div
  have hls : Tendsto (fun h : ℕ ↦ logSlowVar ℓ (renewalQuantile μ h) /
      (ℓ (renewalQuantile μ h) * Real.log (h : ℝ))) atTop (𝓝 1) := by
    simpa only [ℓ, hμ_eq] using tendsto_logSlowVar_div_ell_discretePareto_one
  rw [← hμ_eq] at hq
  obtain ⟨n₀, _, hn₀⟩ := hht.exists_one_lt_renewalQuantile
  have hratio : Tendsto (fun h : ℕ ↦
      (renewalQuantile μ h * (logSlowVar ℓ (renewalQuantile μ h) / ℓ (renewalQuantile μ h))) /
        ((h : ℝ) * Real.log (h : ℝ))) atTop (𝓝 (6 / Real.pi ^ 2)) := by
    have hprod := hq.mul hls
    rw [mul_one] at hprod
    refine hprod.congr' ((eventually_ge_atTop (max 2 n₀)).mono fun h hh ↦ ?_)
    have hh2 : 2 ≤ h := (le_max_left 2 n₀).trans hh
    obtain ⟨_, hℓ_pos, _⟩ := hn₀ h ((le_max_right 2 n₀).trans hh)
    have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (h : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < h))
    dsimp only; field_simp [hh_pos.ne', hlog_pos.ne', hℓ_pos.ne']
  have hratio_pow : Tendsto (fun h : ℕ ↦
      ((renewalQuantile μ h * (logSlowVar ℓ (renewalQuantile μ h) / ℓ (renewalQuantile μ h))) /
        ((h : ℝ) * Real.log (h : ℝ))) ^ (2 * d - 1))
      atTop (𝓝 ((6 / Real.pi ^ 2) ^ (2 * d - 1))) :=
    (Real.continuousAt_rpow_const _ (2 * d - 1) (Or.inl hc_pos.ne')).tendsto.comp hratio
  have hmul := hprop1.mul hratio_pow
  refine hmul.congr' ((eventually_ge_atTop (max 2 n₀)).mono fun h hh ↦ ?_)
  have hh2 : 2 ≤ h := (le_max_left 2 n₀).trans hh
  obtain ⟨hbh1, hℓ_pos, hls_pos⟩ := hn₀ h ((le_max_right 2 n₀).trans hh)
  have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (h : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < h))
  have ha_pos : 0 < renewalQuantile μ h *
      (logSlowVar ℓ (renewalQuantile μ h) / ℓ (renewalQuantile μ h)) :=
    mul_pos (zero_lt_one.trans hbh1) (div_pos hls_pos hℓ_pos)
  dsimp only [Pi.mul_apply]
  rw [Real.div_rpow ha_pos.le (mul_pos hh_pos hlog_pos).le,
    Real.mul_rpow hh_pos.le hlog_pos.le]
  field_simp [(Real.rpow_pos_of_pos ha_pos _).ne',
    (Real.rpow_pos_of_pos hh_pos _).ne', (Real.rpow_pos_of_pos hlog_pos _).ne']

private lemma discreteParetoMeasure_real_Ioi_one {α : ℝ} (hα : 0 < α) :
    (discreteParetoMeasure α).real (Set.Ioi (1 : ℝ)) = 1 - (riemannZeta (1 + α)).re⁻¹ := by
  let _ := isProbabilityMeasure_discreteParetoMeasure hα
  rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← Set.Iio_union_right,
    measureReal_union (Set.disjoint_singleton_right.mpr fun h ↦ lt_irrefl 1 h)
      (measurableSet_singleton _),
    show (discreteParetoMeasure α).real (Set.Iio 1) = 0 by
      simp [measureReal_def, discreteParetoMeasure_Iio_one], zero_add]
  congr 1; simpa using discreteParetoMeasure_real_singleton_nat hα 1

/-- Rational lower bound `12 / 5 ≤ Re(ζ(3 / 2))` derived from the sum-integral lower bound at
`n = 1` (`1 + √2 ≤ Re(ζ(3 / 2))`). -/
theorem twelve_fifths_le_riemannZeta_three_halves :
    (12 / 5 : ℝ) ≤ (riemannZeta (1 + (1 / 2 : ℝ))).re := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  let Z : ℝ := (riemannZeta (1 + (1 / 2 : ℝ))).re
  have hZ_pos : 0 < Z := by
    simpa [Z, discreteParetoRealConst_def] using discreteParetoRealConst_pos hα
  have hb := (discreteParetoMeasure_real_Ioi_bounds hα (le_rfl : 1 ≤ 1)).1
  rw [Nat.cast_one, discreteParetoMeasure_real_Ioi_one hα,
    show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num] at hb
  have hmul := mul_le_mul_of_nonneg_left hb hZ_pos.le
  have hlhs : Z * (((1 / 2 : ℝ) * Z)⁻¹ * (2 : ℝ) ^ (-(1 / 2 : ℝ))) =
      2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by field_simp [hZ_pos.ne']
  have hrhs : Z * (1 - Z⁻¹) = Z - 1 := by field_simp [hZ_pos.ne']
  rw [hlhs, hrhs] at hmul
  have hsq : (2 * (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two]; norm_num
  nlinarith [sq_nonneg (2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) - 7 / 5),
    show 0 < 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) by positivity]

/-- Quantile-exponent counterexample at `α = 1 / 2`: the true quantile coefficient
`((1 / 2) * ζ(3 / 2))^{-2}` is strictly smaller than (and hence unequal to) the misprinted
coefficient `((1 / 2) * ζ(3 / 2))^{-1}`, so `b_h / h^2` does not converge to
`((1 / 2) * ζ(3 / 2))^{-1}`. -/
theorem remark1_quantile_exponent_counterexample :
    let c : ℝ := (1 / 2 : ℝ) * (riemannZeta (1 + (1 / 2 : ℝ))).re
    c ^ (-(1 / (1 / 2 : ℝ))) < c ^ (-1 : ℝ) ∧
      c ^ (-(1 / (1 / 2 : ℝ))) ≠ c ^ (-1 : ℝ) ∧
      ¬ Tendsto (fun h : ℕ ↦
          renewalQuantile (discreteParetoMeasure (1 / 2)) h / (h : ℝ) ^ (1 / (1 / 2 : ℝ)))
        atTop (𝓝 (c ^ (-1 : ℝ))) := by
  intro c
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [twelve_fifths_le_riemannZeta_three_halves]
  have hlt : c ^ (-(1 / (1 / 2 : ℝ))) < c ^ (-1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hc_gt1 (by norm_num)
  refine ⟨hlt, hlt.ne, fun hbad ↦ hlt.ne (tendsto_nhds_unique ?_ hbad)⟩
  exact tendsto_renewalQuantile_discretePareto_div_rpow (α := 1 / 2) (by norm_num) (by norm_num)

/-- Autocovariance-coefficient counterexample at `α = 1 / 2`, `d = 1 / 4`: the printed line-249
discrete-Pareto asymptotic coefficient
`(α Γ((1 - 2d)/α) / ((1 - 2d) Γ(1 - 2d))) (1 / (α ζ(1 + α)))^{2d - 1}` is strictly unequal to
both the direct substitution `(Γ((1 - 2d)/α) / (α Γ(1 - 2d))) (α ζ(1 + α))^{-(2d - 1)/α}` and the
true asymptotic constant
`(Γ(1 - α) / (α ζ(1 + α)))^{(2d - 1)/α} (Γ((1 - 2d)/α) / (α Γ(1 - 2d)))`, witnessed by an
explicit weakly stationary Rademacher linear process (`a_i = i^{-3/4}`) and independent
`discreteParetoMeasure (1 / 2)` renewal interarrivals. -/
theorem remark1_line249_constant_counterexample :
    let α : ℝ := 1 / 2
    let d : ℝ := 1 / 4
    let Z : ℝ := (riemannZeta (1 + α)).re
    let C_rem1 : ℝ :=
      (α * Real.Gamma ((1 - 2 * d) / α) / ((1 - 2 * d) * Real.Gamma (1 - 2 * d))) *
        (1 / (α * Z)) ^ (2 * d - 1)
    let C_prop1_sub : ℝ :=
      (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d))) *
        (α * Z) ^ (-(2 * d - 1) / α)
    let C_true : ℝ :=
      (Real.Gamma (1 - α) / (α * Z)) ^ ((2 * d - 1) / α) *
        (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d)))
    C_rem1 < C_true ∧ C_rem1 ≠ C_true ∧ C_rem1 ≠ C_prop1_sub ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ℤ → Ω → ℝ) (C_tilde : ℝ) (τ : ℕ → Ω → ℕ),
        let σ_X : ℤ → ℝ := autocovariance X P
        IsWeaklyStationary X P ∧ 0 < C_tilde ∧
        Tendsto (fun h : ℕ ↦ σ_X (h : ℤ) / (h : ℝ) ^ (2 * d - 1)) atTop (𝓝 C_tilde) ∧
        IndepFun (fun ω (t : ℤ) ↦ X t ω) (fun ω (i : ℕ) ↦ τ i ω) P ∧
        iIndepFun τ P ∧ (∀ i, Measurable (τ i)) ∧
        (∀ i, IdentDistrib (τ i) (τ 0) P P) ∧ (∀ i ω, 1 ≤ τ i ω) ∧
        HasLaw (fun ω ↦ (τ 0 ω : ℝ)) (discreteParetoMeasure α) P ∧
        (∀ k h : ℕ, cov[sampledDiscProcess X τ (k + h), sampledDiscProcess X τ k; P] =
          sampledDiscAutocov P σ_X τ h) ∧
        Tendsto (fun h : ℕ ↦ sampledDiscAutocov P σ_X τ h / (h : ℝ) ^ ((2 * d - 1) / α))
          atTop (𝓝 (C_tilde * C_true)) ∧
        ¬ Tendsto (fun h : ℕ ↦ sampledDiscAutocov P σ_X τ h / (h : ℝ) ^ ((2 * d - 1) / α))
            atTop (𝓝 (C_tilde * C_rem1)) ∧
        ¬ Tendsto (fun h : ℕ ↦ sampledDiscAutocov P σ_X τ h / (h : ℝ) ^ ((2 * d - 1) / α))
            atTop (𝓝 (C_tilde * C_prop1_sub)) := by
  intro α d Z C_rem1 C_prop1_sub C_true
  have hZ_ge : (12 / 5 : ℝ) ≤ Z := twelve_fifths_le_riemannZeta_three_halves
  have hZ_pos : 0 < Z := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  have h_true_eq : C_true = Z / Real.pi := by
    norm_num [C_true, α, d, Real.Gamma_one_half_eq, Real.Gamma_one, Real.rpow_neg_one]
    field_simp [hsqrt_pi_pos.ne', hpi_pos.ne', hZ_pos.ne']
    nlinarith [Real.mul_self_sqrt hpi_pos.le]
  have h_rem1_sq : C_rem1 ^ 2 = Z / (2 * Real.pi) := by
    dsimp only [C_rem1, α, d]
    rw [show (1 - 2 * (1 / 4 : ℝ)) = 1 / 2 by norm_num,
      show ((1 / 2 : ℝ) / (1 / 2 : ℝ)) = 1 by norm_num,
      show (2 * (1 / 4 : ℝ) - 1) = -(1 / 2 : ℝ) by norm_num,
      Real.Gamma_one_half_eq, Real.Gamma_one]
    have hbase : 0 < 1 / ((1 / 2 : ℝ) * Z) := by positivity
    have hrpow_sq : ((1 / ((1 / 2 : ℝ) * Z)) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 / 2 : ℝ) * Z := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le,
        show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one, one_div, inv_inv]
    rw [mul_pow, hrpow_sq]; field_simp [hsqrt_pi_pos.ne', hpi_pos.ne']
    nlinarith [Real.sq_sqrt hpi_pos.le]
  have h_rem1_pos : 0 < C_rem1 := by
    dsimp only [C_rem1, α, d]
    rw [show (1 - 2 * (1 / 4 : ℝ)) = 1 / 2 by norm_num,
      show ((1 / 2 : ℝ) / (1 / 2 : ℝ)) = 1 by norm_num,
      Real.Gamma_one_half_eq, Real.Gamma_one]; positivity
  have h_prop1_eq : C_prop1_sub = Z / Real.sqrt Real.pi := by
    norm_num [C_prop1_sub, α, d, Real.Gamma_one_half_eq, Real.Gamma_one]
    field_simp [hsqrt_pi_pos.ne']
  have hlt : C_rem1 < C_true := by
    have h1 : 1 / 2 < Z / Real.pi := by
      rw [div_lt_div_iff₀ zero_lt_two hpi_pos]; linarith [Real.pi_lt_four, hZ_ge]
    have hsq_lt : C_rem1 ^ 2 < C_true ^ 2 := by
      rw [h_rem1_sq, h_true_eq, show Z / (2 * Real.pi) = (1 / 2) * (Z / Real.pi) by ring, sq]
      exact mul_lt_mul_of_pos_right h1 (div_pos hZ_pos hpi_pos)
    nlinarith [h_rem1_pos, show 0 < C_true by rw [h_true_eq]; positivity]
  have hlt_sub : C_true < C_prop1_sub := by
    rw [h_true_eq, h_prop1_eq]
    have h1_lt_sqrt : 1 < Real.sqrt Real.pi := by
      nlinarith [Real.sq_sqrt hpi_pos.le, Real.pi_gt_three, hsqrt_pi_pos]
    exact div_lt_div_of_pos_left hZ_pos hsqrt_pi_pos
      (by nlinarith [Real.mul_self_sqrt hpi_pos.le, h1_lt_sqrt, hsqrt_pi_pos])
  refine ⟨hlt, hlt.ne, (hlt.trans hlt_sub).ne, ?_⟩
  let ν : Measure ℕ := TauCeti.Probability.zipfMeasure (1 + α)
  have _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_zipfMeasure (by norm_num [α])
  let P₁ : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let P₂ : Measure (ℤ → ℝ) := Measure.infinitePi (fun _ : ℤ ↦ TauCeti.Probability.rademacherMeasure)
  let Ω := (ℕ → ℕ) × (ℤ → ℝ); let P : Measure Ω := P₁.prod P₂
  let a : ℕ → ℝ := fun i ↦ (i : ℝ) ^ (-(3 : ℝ) / 4)
  have ha : IsLongMemoryFilter a d 1 := ⟨by norm_num [d], by norm_num [d], zero_lt_one,
    tendsto_const_nhds.congr' (eventually_ge_atTop 1 |>.mono fun i hi ↦ by
      dsimp only [a, d]; rw [one_mul, show (1 / 4 : ℝ) - 1 = -(3 : ℝ) / 4 by norm_num,
        div_self (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hi) _).ne'])⟩
  let ε : ℤ → Ω → ℝ := fun j ω ↦ ω.2 j
  have hε_meas : ∀ j : ℤ, Measurable (ε j) := fun j ↦ (measurable_pi_apply j).comp measurable_snd
  have hε_law : ∀ j : ℤ, HasLaw (ε j) TauCeti.Probability.rademacherMeasure P := fun j ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℤ ↦ TauCeti.Probability.rademacherMeasure) j).comp
      measurePreserving_snd).hasLaw
  have hε_indep : iIndepFun ε P := iIndepFun_comp_measurePreserving_poly
    (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℤ ↦ TauCeti.Probability.rademacherMeasure)) measurable_pi_apply measurePreserving_snd
  have hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P :=
    fun j ↦ (hε_law j).identDistrib (hε_law 0)
  have hε_mem : MemLp (ε 0) 2 P :=
    (memLp_two_iff_integrable_sq (hε_meas 0).aestronglyMeasurable).mpr
      ((hε_law 0).integrable_comp (f := fun x : ℝ ↦ x ^ 2)
        (TauCeti.Probability.integrable_pow_rademacherMeasure 2))
  have hε_mean : ∫ ω, ε 0 ω ∂P = 0 :=
    (hε_law 0).integral_eq.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hε_var : Var[ε 0; P] = 1 := by
    rw [variance_eq_integral (hε_meas 0).aemeasurable, hε_mean]
    change ∫ ω, ((fun x : ℝ ↦ (x - 0) ^ 2) ∘ ε 0) ω ∂P = 1
    rw [(hε_law 0).integral_comp (f := fun x : ℝ ↦ (x - 0) ^ 2) (by fun_prop)]
    simp [TauCeti.Probability.integral_pow_rademacherMeasure 2]
  let X : ℤ → Ω → ℝ := linearProcess a ε
  let C_tilde : ℝ := surgailisCoeff 1 d 1
  have hC_pos : 0 < C_tilde := surgailisCoeff_pos zero_lt_one ha.1 ha.2.1 ha.2.2.1
  have hX_stat : IsWeaklyStationary X P := by
    have h0 := integral_linearProcess_eq_zero ha.summable_sq hε_indep hε_ident hε_mem hε_mean
    refine ⟨memLp_two_linearProcess ha.summable_sq hε_indep hε_ident hε_mem hε_mean,
      fun t ↦ by rw [h0 t, h0 0], fun t s ↦ ?_⟩
    rw [covariance_linearProcess_eq ha.summable_sq hε_indep hε_ident hε_mem hε_mean t s,
      covariance_linearProcess_eq ha.summable_sq hε_indep hε_ident hε_mem hε_mean (t - s) 0,
      zero_sub, neg_sub]
  have hσ_X : autocovariance X P = linearAutocov a 1 := funext fun h ↦ by
    rw [autocovariance_apply,
      covariance_linearProcess_eq ha.summable_sq hε_indep hε_ident hε_mem hε_mean h 0,
      hε_var, zero_sub, linearAutocov_neg]
  let φ : ℕ → ℕ := fun k ↦ max 1 k
  let τ : ℕ → Ω → ℕ := fun i ω ↦ φ (ω.1 i)
  have hτ_pos : ∀ i ω, 1 ≤ τ i ω := fun _ _ ↦ le_max_left 1 _
  have hτ_meas : ∀ i, Measurable (τ i) :=
    fun i ↦ Measurable.of_discrete.comp ((measurable_pi_apply i).comp measurable_fst)
  have hτ_indep : iIndepFun τ P := (iIndepFun_comp_measurePreserving_poly
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν))
    measurable_pi_apply measurePreserving_fst).comp (fun _ ↦ φ) (fun _ ↦ Measurable.of_discrete)
  have hω1_law : ∀ i : ℕ, HasLaw (fun ω : Ω ↦ ω.1 i) ν P := fun i ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).comp measurePreserving_fst).hasLaw
  have hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P :=
    fun i ↦ ((hω1_law i).identDistrib (hω1_law 0)).comp Measurable.of_discrete
  have hXτ_indep : IndepFun (fun ω (t : ℤ) ↦ X t ω) (fun ω (i : ℕ) ↦ τ i ω) P :=
    (show IndepFun (Prod.snd : Ω → ℤ → ℝ) (Prod.fst : Ω → ℕ → ℕ) P by
      rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro A B hA hB
      rw [show Prod.snd ⁻¹' A ∩ Prod.fst ⁻¹' B = B ×ˢ A by ext ⟨u, v⟩; simp [and_comm],
        show P (B ×ˢ A) = P₁ B * P₂ A from Measure.prod_prod B A, mul_comm,
        ← Measure.map_apply measurable_snd hA, ← Measure.map_apply measurable_fst hB]
      simp [P, Measure.map_fst_prod, Measure.map_snd_prod]).comp
      (measurable_pi_iff.mpr fun t ↦ measurable_linearProcess_of_measurable a measurable_pi_apply t)
      (measurable_pi_iff.mpr fun i ↦ Measurable.of_discrete.comp (measurable_pi_apply i))
  have hφ_ae : (fun k : ℕ ↦ ((φ k : ℕ) : ℝ)) =ᵐ[ν] (Nat.cast : ℕ → ℝ) := by
    change ∀ᵐ k ∂ν, ((φ k : ℕ) : ℝ) = (k : ℝ)
    rw [ae_iff]
    refine measure_mono_null (fun k (hk : ¬ ((φ k : ℕ) : ℝ) = (k : ℝ)) ↦ ?_)
      (TauCeti.Probability.zipfMeasure_singleton_zero (1 + α))
    by_contra hk0
    exact hk (by dsimp only [φ]; rw [max_eq_right (Nat.one_le_iff_ne_zero.mpr hk0)])
  have hτ0_law : HasLaw (fun ω : Ω ↦ (τ 0 ω : ℝ)) (discreteParetoMeasure α) P := by
    refine ⟨(Measurable.of_discrete.comp (hτ_meas 0)).aemeasurable, ?_⟩
    have hg : Measurable (fun k : ℕ ↦ ((φ k : ℕ) : ℝ)) := Measurable.of_discrete
    have hf : Measurable (fun ω : Ω ↦ ω.1 0) := by
      dsimp only [Ω]; exact (measurable_pi_apply 0).comp measurable_fst
    calc P.map (fun ω ↦ (τ 0 ω : ℝ))
        = P.map ((fun k : ℕ ↦ ((φ k : ℕ) : ℝ)) ∘ (fun ω : Ω ↦ ω.1 0)) := rfl
      _ = (P.map (fun ω : Ω ↦ ω.1 0)).map (fun k : ℕ ↦ ((φ k : ℕ) : ℝ)) :=
            (Measure.map_map hg hf).symm
      _ = ν.map (fun k : ℕ ↦ ((φ k : ℕ) : ℝ)) := by rw [(hω1_law 0).map_eq]
      _ = ν.map (Nat.cast : ℕ → ℝ) := Measure.map_congr hφ_ae
      _ = discreteParetoMeasure α := (discreteParetoMeasure_def α).symm
  have hasymp_X : Tendsto (fun h : ℕ ↦ autocovariance X P (h : ℤ) / (h : ℝ) ^ (2 * d - 1))
      atTop (𝓝 C_tilde) := by simpa only [hσ_X] using tendsto_linearAutocov_div_rpow ha 1
  have hlim_true : Tendsto (fun h : ℕ ↦ sampledDiscAutocov P (autocovariance X P) τ h /
      (h : ℝ) ^ ((2 * d - 1) / α)) atTop (𝓝 (C_tilde * C_true)) := by
    simpa only [C_true, Z, mul_assoc] using tendsto_sampledDiscAutocov_discretePareto_lt_one
      hX_stat ha.1 ha.2.1 hC_pos hasymp_X (by norm_num [α]) (by norm_num [α])
      hτ_indep hτ_meas hτ_ident hτ0_law
  have hmoms := (sampledDiscProcess_moments hX_stat hXτ_indep hτ_indep hτ_meas hτ_ident).2.2
  refine ⟨Ω, inferInstance, P, inferInstance, X, C_tilde, τ, hX_stat, hC_pos, hasymp_X,
    hXτ_indep, hτ_indep, hτ_meas, hτ_ident, hτ_pos, hτ0_law, hmoms, hlim_true, fun hbad ↦ ?_,
    fun hbad ↦ ?_⟩
  · exact hlt.ne (mul_left_cancel₀ hC_pos.ne' (tendsto_nhds_unique hbad hlim_true))
  · exact hlt_sub.ne (mul_left_cancel₀ hC_pos.ne' (tendsto_nhds_unique hlim_true hbad))

end DiscreteParetoQuantiles

/-! ### 3. Expected Harmonic Mean of Uniform Random Variables -/

section HarmonicMeanUniform

/-- Shifted inverse-renewal expectation limit at `α = 1`: for any heavy-tail distribution `μ` of
index `1` with infinite mean, `𝔼[((T_n + 1) / b_n * (ℓ(b_n) / ℓ*(b_n)))⁻¹] → 1`. -/
theorem tendsto_integral_inv_renewalWalk_add_one_alpha_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Δ : ℕ → Ω → ℝ} {μ : Measure ℝ} {ℓ : ℝ → ℝ}
    (hindep : iIndepFun Δ P) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hlaw : ∀ j, HasLaw (Δ j) μ P) (hht : HasHeavyTail μ 1 ℓ) (hnot : ¬ Integrable id μ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (((renewalWalk Δ n ω + 1) / renewalQuantile μ n) *
      (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n)))⁻¹ ∂P) atTop (𝓝 1) := by
  let _ := hindep.isProbabilityMeasure
  let _ := hht.isProbabilityMeasure
  have hΔ_nn (j : ℕ) : ∀ᵐ ω ∂P, 0 ≤ Δ j ω := by
    have h0 := (hlaw j).map_eq ▸ hht.measure_Iic_zero
    rw [Measure.map_apply (hΔ_meas j) measurableSet_Iic, measure_eq_zero_iff_ae_notMem] at h0
    exact h0.mono fun _ hω ↦ (not_le.mp hω).le
  have hT_nn (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ renewalWalk Δ n ω := by
    have hall := (ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr fun j _ ↦ hΔ_nn j
    exact hall.mono fun ω hω ↦ by rw [renewalWalk_def]; exact Finset.sum_nonneg fun j hj ↦ hω j hj
  obtain ⟨n₀, _, hn₀, C, hC⟩ := lemma_technical_iii hindep hΔ_meas hlaw hht
  let r : ℕ → ℝ := fun n ↦
    (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n)) / renewalQuantile μ n
  let Z₀ : ℕ → Ω → ℝ := fun n ω ↦
    (renewalWalk Δ n ω / renewalQuantile μ n) *
      (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n))
  let Z₁ : ℕ → Ω → ℝ := fun n ω ↦
    ((renewalWalk Δ n ω + 1) / renewalQuantile μ n) *
      (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n))
  have hr_lim : Tendsto r atTop (𝓝 0) :=
    (hht.tendsto_div_logSlowVar_zero.comp hht.tendsto_renewalQuantile_atTop).div_atTop
      hht.tendsto_renewalQuantile_atTop
  have hZ₀_prob := tendstoInMeasure_renewalWalk_div_alpha_one hindep hΔ_meas hlaw hht hnot
  have hZ₁_prob : TendstoInMeasure P Z₁ atTop (fun _ ↦ (1 : ℝ)) := by
    rw [tendstoInMeasure_iff_measureReal_norm] at hZ₀_prob ⊢
    intro ε hε; refine squeeze_zero_norm' ?_ (hZ₀_prob (ε / 2) (half_pos hε))
    filter_upwards [hr_lim.eventually (Metric.ball_mem_nhds 0 (half_pos hε))] with n hrn
    rw [Real.dist_eq, sub_zero] at hrn; rw [Real.norm_of_nonneg measureReal_nonneg]
    refine measureReal_mono fun ω (hω : ε ≤ ‖Z₁ n ω - 1‖) ↦ ?_
    have htri : ‖Z₁ n ω - 1‖ ≤ ‖Z₀ n ω - 1‖ + |r n| := by
      rw [show Z₁ n ω - 1 = (Z₀ n ω - 1) + r n by dsimp only [Z₁, Z₀, r]; ring, ← Real.norm_eq_abs]
      exact norm_add_le _ _
    change ε / 2 ≤ ‖Z₀ n ω - 1‖; linarith
  have hZ₁_meas (n : ℕ) : Measurable (Z₁ n) :=
    (((measurable_renewalWalk hΔ_meas n).add_const 1).div_const _).mul measurable_const
  have hd : TendstoInDistribution Z₁ atTop (fun _ : Ω ↦ (1 : ℝ)) (fun _ ↦ P) P :=
    hZ₁_prob.tendstoInDistribution fun n ↦ (hZ₁_meas n).aemeasurable
  have hZ₁_pos (n : ℕ) (hn : n₀ ≤ n) : ∀ᵐ ω ∂P, 0 < Z₁ n ω := by
    obtain ⟨hbn1, hℓ_pos, hls_pos⟩ := hn₀ n hn
    exact (hT_nn n).mono fun _ hT ↦
      mul_pos (div_pos (by linarith) (zero_lt_one.trans hbn1)) (div_pos hℓ_pos hls_pos)
  have hZ₁_int2 (n : ℕ) (hn : n₀ ≤ n) : Integrable (fun ω ↦ (Z₁ n ω) ^ (-2 : ℝ)) P := by
    obtain ⟨hbn1, hℓ_pos, hls_pos⟩ := hn₀ n hn
    have hrn_pos : 0 < r n := div_pos (div_pos hℓ_pos hls_pos) (zero_lt_one.trans hbn1)
    refine Integrable.of_bound ((hZ₁_meas n).pow_const (-2 : ℝ)).aestronglyMeasurable
      ((r n) ^ (-2 : ℝ)) ((hT_nn n).mono fun ω hT ↦ ?_)
    have hle : r n ≤ Z₁ n ω := by
      rw [show r n = (1 / renewalQuantile μ n) *
          (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n)) by dsimp only [r]; ring]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) (zero_lt_one.trans hbn1).le)
        (div_nonneg hℓ_pos.le hls_pos.le)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hrn_pos.trans_le hle).le _)]
    exact Real.rpow_le_rpow_of_nonpos hrn_pos hle (by norm_num)
  have hlim := tendsto_integral_rpow_neg_of_tendstoInDistribution
    (a := 1) (p := 2) zero_lt_one one_lt_two hZ₁_meas measurable_const hd
    hZ₁_pos hZ₁_int2 hC (ae_of_all _ fun _ ↦ zero_lt_one) (integrable_const _)
  rw [show (∫ _ : Ω, (1 : ℝ) ^ (-1 : ℝ) ∂P) = 1 by simp] at hlim
  exact hlim.congr fun n ↦ integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    dsimp only [Z₁]; rw [Real.rpow_neg_one])

/-- Inverse-renewal expectation limit under an arbitrary positive lower support bound
`μ (Set.Iio c) = 0` (`0 < c`): when `Δ_j` are i.i.d. with `HasHeavyTail μ 1 ℓ` and `𝔼[Δ₁] = ∞`,
`𝔼[(T_n / b_n * (ℓ(b_n) / ℓ*(b_n)))⁻¹] → 1`. -/
theorem tendsto_integral_inv_renewalWalk_alpha_one_of_pos_lower_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Δ : ℕ → Ω → ℝ} {μ : Measure ℝ} {ℓ : ℝ → ℝ}
    {c : ℝ} (hc : 0 < c) (hindep : iIndepFun Δ P) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hlaw : ∀ j, HasLaw (Δ j) μ P) (hht : HasHeavyTail μ 1 ℓ) (hnot : ¬ Integrable id μ)
    (hsupp : μ (Set.Iio c) = 0) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ((renewalWalk Δ n ω / renewalQuantile μ n) *
      (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n)))⁻¹ ∂P) atTop (𝓝 1) := by
  let _ := hindep.isProbabilityMeasure
  have hΔ_ge (j : ℕ) : ∀ᵐ ω ∂P, c ≤ Δ j ω := by
    have h0 := (hlaw j).map_eq ▸ hsupp
    rw [Measure.map_apply (hΔ_meas j) measurableSet_Iio, measure_eq_zero_iff_ae_notMem] at h0
    exact h0.mono fun _ hω ↦ not_lt.mp hω
  have hT_ge (n : ℕ) : ∀ᵐ ω ∂P, (n : ℝ) * c ≤ renewalWalk Δ n ω := by
    have hall := (ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr fun j _ ↦ hΔ_ge j
    exact hall.mono fun ω hω ↦ by
      rw [renewalWalk_def]
      exact (by simp : (n : ℝ) * c = ∑ _ ∈ Finset.range n, c).trans_le
        (Finset.sum_le_sum fun j hj ↦ hω j hj)
  obtain ⟨n₀, _, hn₀⟩ := hht.exists_one_lt_renewalQuantile
  let Z : ℝ → ℕ → Ω → ℝ := fun a n ω ↦ ((renewalWalk Δ n ω + a) / renewalQuantile μ n) *
    (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n))
  let s : ℕ → ℝ := fun n ↦
    renewalQuantile μ n * (logSlowVar ℓ (renewalQuantile μ n) / ℓ (renewalQuantile μ n))
  have hZ_inv {a : ℝ} {n : ℕ} (hn : n₀ ≤ n) {ω : Ω} (hTa : 0 < renewalWalk Δ n ω + a) :
      (Z a n ω)⁻¹ = s n / (renewalWalk Δ n ω + a) := by
    obtain ⟨hbn1, hℓ_pos, hls_pos⟩ := hn₀ n hn
    dsimp only [Z, s]
    field_simp [hTa.ne', (zero_lt_one.trans hbn1).ne', hℓ_pos.ne', hls_pos.ne']
  have hint_Z (a : ℝ) (ha : 0 ≤ a) (n : ℕ) (hn : n₀ ≤ n) : Integrable (fun ω ↦ (Z a n ω)⁻¹) P := by
    obtain ⟨hbn1, hℓ_pos, hls_pos⟩ := hn₀ n hn
    have hs_pos : 0 < s n := mul_pos (zero_lt_one.trans hbn1) (div_pos hls_pos hℓ_pos)
    have hnc_pos : 0 < (n : ℝ) * c := mul_pos (Nat.cast_pos.mpr (by omega)) hc
    refine Integrable.of_bound
      (((((measurable_renewalWalk hΔ_meas n).add_const a).div_const _).mul
        measurable_const).inv).aestronglyMeasurable
      (s n / ((n : ℝ) * c)) ((hT_ge n).mono fun ω hT ↦ ?_)
    have hTa : 0 < renewalWalk Δ n ω + a := by linarith
    rw [hZ_inv hn hTa, Real.norm_of_nonneg (div_nonneg hs_pos.le hTa.le)]
    exact div_le_div_of_nonneg_left hs_pos.le hnc_pos (by linarith)
  have hshift' : Tendsto (fun n : ℕ ↦ ∫ ω, (Z 1 n ω)⁻¹ ∂P) atTop (𝓝 1) :=
    tendsto_integral_inv_renewalWalk_add_one_alpha_one hindep hΔ_meas hlaw hht hnot
  have hdiff_lim : Tendsto
      (fun n : ℕ ↦ (∫ ω, (Z 0 n ω)⁻¹ ∂P) - ∫ ω, (Z 1 n ω)⁻¹ ∂P) atTop (𝓝 0) := by
    have hbound_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) * c)⁻¹ * ∫ ω, (Z 1 n ω)⁻¹ ∂P) atTop (𝓝 0) := by
      have hnc_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * c) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const hc
      simpa [zero_mul] using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hnc_top).mul hshift'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop n₀] with n hn
      obtain ⟨hbn1, hℓ_pos, hls_pos⟩ := hn₀ n hn
      have hnc_pos : 0 < (n : ℝ) * c := mul_pos (Nat.cast_pos.mpr (by omega)) hc
      rw [sub_nonneg]
      refine integral_mono_ae (hint_Z 1 zero_le_one n hn) (hint_Z 0 le_rfl n hn)
        ((hT_ge n).mono fun ω hT ↦ ?_)
      exact inv_anti₀ (mul_pos (div_pos (by linarith) (zero_lt_one.trans hbn1))
        (div_pos hℓ_pos hls_pos)) (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) (zero_lt_one.trans hbn1).le)
          (div_nonneg hℓ_pos.le hls_pos.le))
    · filter_upwards [eventually_ge_atTop n₀] with n hn
      obtain ⟨hbn1, hℓ_pos, hls_pos⟩ := hn₀ n hn
      have hZ₀_int := hint_Z 0 le_rfl n hn
      have hZ₁_int := hint_Z 1 zero_le_one n hn
      have hs_pos : 0 < s n := mul_pos (zero_lt_one.trans hbn1) (div_pos hls_pos hℓ_pos)
      have hnc_pos : 0 < (n : ℝ) * c := mul_pos (Nat.cast_pos.mpr (by omega)) hc
      rw [← integral_sub hZ₀_int hZ₁_int, ← integral_const_mul]
      refine integral_mono_ae (hZ₀_int.sub hZ₁_int) (hZ₁_int.const_mul _)
        ((hT_ge n).mono fun ω hT ↦ ?_)
      have hT0 : 0 < renewalWalk Δ n ω := hnc_pos.trans_le hT
      change (Z 0 n ω)⁻¹ - (Z 1 n ω)⁻¹ ≤ ((n : ℝ) * c)⁻¹ * (Z 1 n ω)⁻¹
      rw [hZ_inv hn (by linarith : 0 < renewalWalk Δ n ω + 0), add_zero,
        hZ_inv hn (by linarith : 0 < renewalWalk Δ n ω + 1),
        show s n / renewalWalk Δ n ω - s n / (renewalWalk Δ n ω + 1) =
          (renewalWalk Δ n ω)⁻¹ * (s n / (renewalWalk Δ n ω + 1)) by
            field_simp [hT0.ne', (by linarith : renewalWalk Δ n ω + 1 ≠ 0)]; ring]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hnc_pos hT) (div_nonneg hs_pos.le (by linarith))
  have hsum := hdiff_lim.add hshift'; rw [zero_add] at hsum
  exact hsum.congr fun n ↦ by
    rw [sub_add_cancel]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by dsimp only [Z]; rw [add_zero])

/-- Inverse-renewal expectation limit: when `Δ_j` are i.i.d. supported on `[1, ∞)`
(`μ (Set.Iio 1) = 0`) with `HasHeavyTail μ 1 ℓ` and `𝔼[Δ₁] = ∞`,
`𝔼[(T_n / b_n * (ℓ(b_n) / ℓ*(b_n)))⁻¹] → 1`. -/
theorem tendsto_integral_inv_renewalWalk_alpha_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Δ : ℕ → Ω → ℝ} {μ : Measure ℝ} {ℓ : ℝ → ℝ}
    (hindep : iIndepFun Δ P) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hlaw : ∀ j, HasLaw (Δ j) μ P) (hht : HasHeavyTail μ 1 ℓ) (hnot : ¬ Integrable id μ)
    (hsupp : μ (Set.Iio 1) = 0) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ((renewalWalk Δ n ω / renewalQuantile μ n) *
      (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n)))⁻¹ ∂P) atTop (𝓝 1) :=
  tendsto_integral_inv_renewalWalk_alpha_one_of_pos_lower_bound zero_lt_one hindep hΔ_meas hlaw hht
    hnot hsupp

/-- Continuous `(0, ∞)` heavy-tail counterexample at `α = 1` for `\label{log_lim}`: for the
atomless probability law `μ = (1/2) (Pareto(1, 1)#exp(-·)) + (1/2) Pareto(1, 1)` supported on
`(0, ∞)`, every standing assumption (`μ (Iic 0) = 0`, `HasHeavyTail μ 1 (fun _ ↦ 1/2)`,
`𝔼[Δ₁] = ∞`) holds, yet `(T_n)⁻¹` and the normalized `\label{log_lim}` integrand fail to be
integrable for all `n ≥ 1`, so Lean's Bochner integral equals `0` and fails to converge to `1`. -/
theorem log_lim_support_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Δ : ℕ → Ω → ℝ) (μ : Measure ℝ) (ℓ : ℝ → ℝ),
      HasHeavyTail μ 1 ℓ ∧ NullSingletonClass μ ∧ ¬ Integrable id μ ∧
      iIndepFun Δ P ∧ (∀ j, Measurable (Δ j)) ∧ (∀ j, HasLaw (Δ j) μ P) ∧
      (∀ n ≥ 1, ¬ Integrable (fun ω ↦ (renewalWalk Δ n ω)⁻¹) P) ∧
      (∃ n₀ ≥ 1, ∀ n ≥ n₀, ¬ Integrable (fun ω ↦ ((renewalWalk Δ n ω / renewalQuantile μ n) *
        (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n)))⁻¹) P) ∧
      ¬ Tendsto (fun n : ℕ ↦ ∫ ω, ((renewalWalk Δ n ω / renewalQuantile μ n) *
        (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n)))⁻¹ ∂P) atTop (𝓝 1) := by
  let ν : Measure ℝ := paretoMeasure 1 1
  have hν_prob : IsProbabilityMeasure ν :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure one_pos one_pos
  let φ : ℝ → ℝ := fun w ↦ Real.exp (-w)
  have hφ_meas : Measurable φ := (Real.continuous_exp.comp continuous_neg).measurable
  let μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • (ν.map φ) + (1 / 2 : ℝ≥0∞) • ν
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ, mul_one,
      one_div, ENNReal.inv_two_add_inv_two]⟩
  have hμ_Iic0 : μ (Set.Iic 0) = 0 := by
    have hmap0 : (ν.map φ) (Set.Iic 0) = 0 := by
      rw [Measure.map_apply hφ_meas measurableSet_Iic,
        show φ ⁻¹' Set.Iic 0 = ∅ by ext w; simp [φ, (Real.exp_pos _).not_ge], measure_empty]
    have hν0 : ν (Set.Iic 0) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      exact (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 1).mono fun _ (hw : 1 ≤ _) ↦ by
        simp only [Set.mem_Iic, not_le]; linarith
    simp [μ, hmap0, hν0]
  have hν_Ici : ∀ {x : ℝ}, 1 ≤ x → ν.real (Set.Ici x) = x⁻¹ := fun {x} hx ↦ by
    have h_no_atom : ν {x} = 0 := by
      dsimp only [ν]
      rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal,
        withDensity_apply _ (measurableSet_singleton x),
        Measure.restrict_eq_zero.mpr (Real.volume_singleton (a := x)), lintegral_zero_measure]
    have h_eq_ioi : ν.real (Set.Ici x) = ν.real (Set.Ioi x) := by
      rw [← Set.Ioi_union_left, measureReal_union
        (Set.disjoint_singleton_right.mpr Set.self_notMem_Ioi) (measurableSet_singleton x),
        show ν.real {x} = 0 by simp [measureReal_def, h_no_atom], add_zero]
    rw [h_eq_ioi, ← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
      ← cdf_eq_real, TauCeti.Probability.cdf_paretoMeasure_eq one_pos one_pos x,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx), sub_sub_cancel, one_div,
      Real.rpow_one]
  let ℓ : ℝ → ℝ := fun _ ↦ 1 / 2
  have hht : HasHeavyTail μ 1 ℓ := by
    rw [hasHeavyTail_iff]
    refine ⟨hμ_prob, hμ_Iic0, one_pos, le_rfl, isSlowlyVarying_const (by norm_num), fun x hx ↦ ?_⟩
    have hmap_Ici : (ν.map φ) (Set.Ici x) = 0 := by
      rw [Measure.map_apply hφ_meas measurableSet_Ici, measure_eq_zero_iff_ae_notMem]
      exact (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 1).mono fun w (hw : 1 ≤ w) ↦ by
        simp only [Set.mem_preimage, Set.mem_Ici, φ, not_le]
        exact (Real.exp_lt_one_iff.mpr (by linarith)).trans_le hx
    have hhalf_real : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by simp
    simp only [measureReal_def, μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hmap_Ici, mul_zero, zero_add, ENNReal.toReal_mul, hhalf_real]
    change (1 / 2 : ℝ) * ν.real (Set.Ici x) = x ^ (-1 : ℝ) * (1 / 2)
    rw [hν_Ici hx, Real.rpow_neg_one, mul_comm]
  have hμ_noAtoms : NullSingletonClass μ := ⟨fun x ↦ by
    have hν_sing (y : ℝ) : ν {y} = 0 := by
      dsimp only [ν]
      rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal,
        withDensity_apply _ (measurableSet_singleton y),
        Measure.restrict_eq_zero.mpr (Real.volume_singleton (a := y)), lintegral_zero_measure]
    have hmap_sing : (ν.map φ) {x} = 0 := by
      rw [Measure.map_apply hφ_meas (measurableSet_singleton x)]
      by_cases hx : 0 < x
      · have hpre : φ ⁻¹' {x} = {-Real.log x} := by
          ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff, φ]
          exact ⟨fun h ↦ by have hl := congrArg Real.log h; rw [Real.log_exp] at hl; linarith,
            fun h ↦ by rw [h, neg_neg, Real.exp_log hx]⟩
        rw [hpre, hν_sing]
      · rw [show φ ⁻¹' {x} = ∅ by ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, φ]; exact fun h ↦ hx (h ▸ Real.exp_pos _),
          measure_empty]
    simp [μ, hmap_sing, hν_sing]⟩
  have hnot : ¬ Integrable id μ := fun hint ↦ by
    have hle : (1 / 2 : ℝ≥0∞) • ν ≤ μ := Measure.le_iff.mpr fun s _ ↦ by
      dsimp only [μ]; rw [FunLike.coe_add, Pi.add_apply]; exact le_add_self
    have hint_smul : Integrable id ((1 / 2 : ℝ≥0∞) • ν) := hint.mono_measure hle
    have hint_ν : Integrable id ν :=
      (integrable_smul_measure (by simp) (by simp)).mp hint_smul
    exact TauCeti.Probability.not_integrable_id_paretoMeasure one_pos one_pos le_rfl hint_ν
  let Ω := ℕ → ℝ
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let Δ : ℕ → Ω → ℝ := fun j ω ↦ ω j
  have hindep : iIndepFun Δ P := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)
  have hΔ_meas : ∀ j, Measurable (Δ j) := measurable_pi_apply
  have hlaw : ∀ j, HasLaw (Δ j) μ P :=
    fun j ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) j).hasLaw
  have hnot_inv : ∀ n ≥ 1, ¬ Integrable (fun ω ↦ (renewalWalk Δ n ω)⁻¹) P := fun n hn hint_inv ↦ by
    have h_bd : ∀ k : ℕ,
        (Real.exp ((k : ℝ) + 1) / (n : ℝ)) * ((2 * ((k : ℝ) + 1))⁻¹) ^ n ≤
          ∫ ω, ‖(renewalWalk Δ n ω)⁻¹‖ ∂P := fun k ↦ by
      let u : ℝ := Real.exp (-((k : ℝ) + 1))
      let E : Set Ω := ⋂ j ∈ Finset.range n, (fun ω : Ω ↦ Δ j ω) ⁻¹' Set.Ioc 0 u
      have hE_meas : MeasurableSet E :=
        Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_Ioc.preimage (hΔ_meas j)
      have hPE_eq : P E = (μ (Set.Ioc 0 u)) ^ n := by
        have hm := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep)
          (Finset.range n) (sets := fun _ ↦ Set.Ioc 0 u) (fun _ _ ↦ measurableSet_Ioc)
        rw [show E = ⋂ i ∈ Finset.range n, (fun ω ↦ Δ i ω) ⁻¹' Set.Ioc 0 u from rfl, hm]
        have hfac : ∀ j ∈ Finset.range n, P ((fun ω ↦ Δ j ω) ⁻¹' Set.Ioc 0 u) = μ (Set.Ioc 0 u) :=
          fun j _ ↦ by rw [← Measure.map_apply (hΔ_meas j) measurableSet_Ioc, (hlaw j).map_eq]
        rw [Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_range]
      have hμ_ge : ENNReal.ofReal ((2 * ((k : ℝ) + 1))⁻¹) ≤ μ (Set.Ioc 0 u) := by
        have hpre : φ ⁻¹' Set.Ioc 0 u = Set.Ici ((k : ℝ) + 1) := by
          ext w; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ici, φ, u, Real.exp_pos,
            true_and, Real.exp_le_exp]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
        have hν_eq : ν (Set.Ici ((k : ℝ) + 1)) = ENNReal.ofReal ((k : ℝ) + 1)⁻¹ := by
          rw [← hν_Ici hk1, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]
        calc ENNReal.ofReal ((2 * ((k : ℝ) + 1))⁻¹)
            = (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ((k : ℝ) + 1)⁻¹ := by
              rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
                  rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two]; simp,
                ← ENNReal.ofReal_mul (by norm_num), mul_inv, one_div]
          _ = ((1 / 2 : ℝ≥0∞) • (ν.map φ)) (Set.Ioc 0 u) := by
              rw [smul_apply, smul_eq_mul, Measure.map_apply hφ_meas measurableSet_Ioc,
                hpre, hν_eq]
          _ ≤ μ (Set.Ioc 0 u) := by
              dsimp only [μ]; rw [FunLike.coe_add, Pi.add_apply]; exact le_self_add
      have hPE_real : ((2 * ((k : ℝ) + 1))⁻¹) ^ n ≤ P.real E := by
        rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P E),
          ENNReal.ofReal_pow (by positivity), hPE_eq]
        exact pow_le_pow_left' hμ_ge n
      have h_on_E : ∀ ω ∈ E, Real.exp ((k : ℝ) + 1) / (n : ℝ) ≤ ‖(renewalWalk Δ n ω)⁻¹‖ :=
        fun ω hω ↦ by
          have hmem : ∀ j ∈ Finset.range n, 0 < Δ j ω ∧ Δ j ω ≤ u := fun j hj ↦
            (Set.mem_iInter₂.mp hω j hj : Δ j ω ∈ Set.Ioc 0 u)
          have hT_pos : 0 < renewalWalk Δ n ω := by
            rw [renewalWalk_apply]
            exact Finset.sum_pos' (fun j hj ↦ (hmem j hj).1.le)
              ⟨0, Finset.mem_range.mpr hn, (hmem 0 (Finset.mem_range.mpr hn)).1⟩
          have hT_le : renewalWalk Δ n ω ≤ (n : ℝ) * u := by
            rw [renewalWalk_apply]
            simpa only [Finset.card_range, nsmul_eq_mul] using
              Finset.sum_le_card_nsmul (Finset.range n) _ u fun j hj ↦ (hmem j hj).2
          have hinv_le := inv_anti₀ hT_pos hT_le
          have heq_rhs : ((n : ℝ) * u)⁻¹ = Real.exp ((k : ℝ) + 1) / (n : ℝ) := by
            dsimp only [u]; rw [mul_inv, Real.exp_neg, inv_inv, div_eq_mul_inv, mul_comm]
          rw [Real.norm_of_nonneg (inv_nonneg.mpr hT_pos.le)]
          exact heq_rhs ▸ hinv_le
      have h_int1 : P.real E * (Real.exp ((k : ℝ) + 1) / (n : ℝ)) ≤
          ∫ ω in E, ‖(renewalWalk Δ n ω)⁻¹‖ ∂P := by
        rw [← smul_eq_mul, ← setIntegral_const]
        exact setIntegral_mono_on (integrable_const _).integrableOn hint_inv.norm.integrableOn
          hE_meas h_on_E
      calc (Real.exp ((k : ℝ) + 1) / (n : ℝ)) * ((2 * ((k : ℝ) + 1))⁻¹) ^ n
          = ((2 * ((k : ℝ) + 1))⁻¹) ^ n * (Real.exp ((k : ℝ) + 1) / (n : ℝ)) := mul_comm _ _
        _ ≤ P.real E * (Real.exp ((k : ℝ) + 1) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hPE_real (by positivity)
        _ ≤ ∫ ω in E, ‖(renewalWalk Δ n ω)⁻¹‖ ∂P := h_int1
        _ ≤ ∫ ω, ‖(renewalWalk Δ n ω)⁻¹‖ ∂P :=
            setIntegral_le_integral hint_inv.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
    have hlim_top : Tendsto (fun k : ℕ ↦
        (Real.exp ((k : ℝ) + 1) / (n : ℝ)) * ((2 * ((k : ℝ) + 1))⁻¹) ^ n) atTop atTop := by
      have hcast_top : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hbase_top := (Real.tendsto_exp_div_pow_atTop n).comp hcast_top
      have hc_pos : 0 < (n : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n :=
        mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn)) (pow_pos (by norm_num) n)
      refine (Tendsto.const_mul_atTop hc_pos hbase_top).congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [mul_inv, mul_pow, div_eq_mul_inv]; ring
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hlim_top.eventually_gt_atTop
      (∫ ω, ‖(renewalWalk Δ n ω)⁻¹‖ ∂P))
    exact not_lt.mpr (h_bd k) (hk k le_rfl)
  obtain ⟨n₀, hn₀_pos, hn₀⟩ := hht.exists_one_lt_renewalQuantile
  have hnot_norm : ∀ n ≥ n₀, ¬ Integrable (fun ω ↦ ((renewalWalk Δ n ω / renewalQuantile μ n) *
      (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n)))⁻¹) P := fun n hn hint ↦ by
    obtain ⟨hb1, hℓ_pos, hls_pos⟩ := hn₀ n hn
    let s : ℝ := renewalQuantile μ n *
      (logSlowVar ℓ (renewalQuantile μ n) / ℓ (renewalQuantile μ n))
    have heq : (fun ω ↦ s⁻¹ * ((renewalWalk Δ n ω / renewalQuantile μ n) *
        (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n)))⁻¹) =
        fun ω ↦ (renewalWalk Δ n ω)⁻¹ := funext fun ω ↦ by
      dsimp only [s]; simp only [mul_inv, inv_div]
      have hcancel : (renewalQuantile μ n)⁻¹ *
          (ℓ (renewalQuantile μ n) / logSlowVar ℓ (renewalQuantile μ n)) *
          (renewalQuantile μ n *
            (logSlowVar ℓ (renewalQuantile μ n) / ℓ (renewalQuantile μ n))) = 1 := by
        field_simp [hb1.ne', hℓ_pos.ne', hls_pos.ne']
      rw [show (renewalQuantile μ n / renewalWalk Δ n ω) *
          (logSlowVar ℓ (renewalQuantile μ n) / ℓ (renewalQuantile μ n)) =
          (renewalQuantile μ n * (logSlowVar ℓ (renewalQuantile μ n) /
            ℓ (renewalQuantile μ n))) * (renewalWalk Δ n ω)⁻¹ by ring,
        ← mul_assoc, hcancel, one_mul]
    exact hnot_inv n (by omega) (heq ▸ hint.const_mul s⁻¹)
  refine ⟨Ω, inferInstance, P, inferInstance, Δ, μ, ℓ, hht, hμ_noAtoms, hnot, hindep, hΔ_meas,
    hlaw, hnot_inv, ⟨n₀, by omega, hnot_norm⟩, fun hlim ↦ one_ne_zero (tendsto_nhds_unique hlim
      (tendsto_const_nhds.congr' ((eventually_ge_atTop n₀).mono fun n hn ↦
        (integral_undef (hnot_norm n hn)).symm)))⟩

/-- Canonical `Unif(0, 1)` Lebesgue restriction `volume.restrict (Set.Ioo 0 1)` is a probability
measure. -/
theorem isProbabilityMeasure_volume_restrict_Ioo_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩

/-- Reciprocal transformation of `Unif(0, 1)`: if `U` has law `volume.restrict (Set.Ioo 0 1)`, then
`U⁻¹` has law `paretoMeasure 1 1`. -/
theorem hasLaw_inv_uniform_Ioo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    (hlaw : HasLaw U (volume.restrict (Set.Ioo (0 : ℝ) 1)) P) :
    HasLaw (fun ω ↦ (U ω)⁻¹) (paretoMeasure 1 1) P := by
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_volume_restrict_Ioo_zero_one
  let _ : IsProbabilityMeasure (ν.map Inv.inv) :=
    ⟨by rw [Measure.map_apply measurable_inv MeasurableSet.univ]; simp⟩
  let _ : IsProbabilityMeasure (paretoMeasure 1 1) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure one_pos one_pos
  have hmap_eq : ν.map Inv.inv = paretoMeasure 1 1 := by
    refine Measure.eq_of_cdf _ _ ?_; ext x
    rw [cdf_eq_real, map_measureReal_apply measurable_inv measurableSet_Iic,
      TauCeti.Probability.cdf_paretoMeasure_eq one_pos one_pos]
    by_cases hx : x < 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
      have hempty : Inv.inv ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hu_inv hu0 hu1; linarith [(one_lt_inv₀ hu0).mpr hu1]
      dsimp only [ν]
      rw [measureReal_def, Measure.restrict_apply (measurable_inv measurableSet_Iic),
        hempty, measure_empty, ENNReal.toReal_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
      have h1x : 1 ≤ x := not_lt.mp hx
      have hx_pos : 0 < x := zero_lt_one.trans_le h1x
      have hset : Inv.inv ⁻¹' Set.Iic x ∩ Set.Ioo (0 : ℝ) 1 = Set.Ico (x⁻¹) 1 := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ico]
        exact ⟨fun ⟨hu_inv, hu0, hu1⟩ ↦ ⟨(inv_le_comm₀ hx_pos hu0).mpr hu_inv, hu1⟩,
          fun ⟨hxu, hu1⟩ ↦ ⟨(inv_le_comm₀ hx_pos ((inv_pos.mpr hx_pos).trans_le hxu)).mp hxu,
            (inv_pos.mpr hx_pos).trans_le hxu, hu1⟩⟩
      rw [Real.rpow_one, one_div]
      simp only [ν, measureReal_def, Measure.restrict_apply (measurable_inv measurableSet_Iic),
        hset, Real.volume_Ico]
      rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1x))]
  let Umk : Ω → ℝ := hlaw.aemeasurable.mk U
  have hUmk_ae : U =ᵐ[P] Umk := hlaw.aemeasurable.ae_eq_mk
  refine ⟨measurable_inv.comp_aemeasurable hlaw.aemeasurable, ?_⟩
  calc P.map (fun ω ↦ (U ω)⁻¹)
      = P.map (Inv.inv ∘ Umk) := Measure.map_congr (hUmk_ae.mono fun _ h ↦ congrArg Inv.inv h)
    _ = (P.map Umk).map Inv.inv :=
        (Measure.map_map measurable_inv hlaw.aemeasurable.measurable_mk).symm
    _ = ν.map Inv.inv := by rw [← Measure.map_congr hUmk_ae, hlaw.map_eq]
    _ = paretoMeasure 1 1 := hmap_eq

/-- Standard `Pareto(1, 1)` satisfies `HasHeavyTail (paretoMeasure 1 1) 1 (fun _ ↦ 1)`. -/
theorem hasHeavyTail_paretoMeasure_one : HasHeavyTail (paretoMeasure 1 1) 1 (fun _ ↦ 1) := by
  let _ := ProbabilityTheory.isProbabilityMeasure_paretoMeasure one_pos one_pos
  rw [hasHeavyTail_iff]
  refine ⟨inferInstance, ?_, one_pos, le_rfl, isSlowlyVarying_const one_pos, fun x hx ↦ ?_⟩
  · rw [measure_eq_zero_iff_ae_notMem]
    exact (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 1).mono fun _ (hy : 1 ≤ _) ↦ by
      simp only [Set.mem_Iic, not_le]; linarith
  · have h_no_atom : (paretoMeasure 1 1) {x} = 0 := by
      rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal,
        withDensity_apply _ (measurableSet_singleton x),
        Measure.restrict_eq_zero.mpr (Real.volume_singleton (a := x)), lintegral_zero_measure]
    have h_eq_ioi : (paretoMeasure 1 1).real (Set.Ici x) =
        (paretoMeasure 1 1).real (Set.Ioi x) := by
      rw [← Set.Ioi_union_left, measureReal_union
        (Set.disjoint_singleton_right.mpr Set.self_notMem_Ioi) (measurableSet_singleton x),
        show (paretoMeasure 1 1).real {x} = 0 by simp [measureReal_def, h_no_atom], add_zero]
    rw [h_eq_ioi, ← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
      ← cdf_eq_real, TauCeti.Probability.cdf_paretoMeasure_eq one_pos one_pos x,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx), sub_sub_cancel, one_div,
      Real.rpow_one, Real.rpow_neg_one, mul_one]

/-- Exact quantile identity `renewalQuantile (paretoMeasure 1 1) n = n` for `n ≥ 2`. -/
theorem renewalQuantile_paretoMeasure_one {n : ℕ} (hn : 2 ≤ n) :
    renewalQuantile (paretoMeasure 1 1) n = (n : ℝ) := by
  let _ := ProbabilityTheory.isProbabilityMeasure_paretoMeasure one_pos one_pos
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hu : 1 - (n : ℝ)⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hn_gt1),
      sub_lt_self 1 (inv_pos.mpr (zero_lt_one.trans hn_gt1))⟩
  have hcdf := ProbabilityTheory.isCdf_cdf (paretoMeasure 1 1)
  have heq_q : renewalQuantile (paretoMeasure 1 1) n =
      (paretoMeasure 1 1).quantile (1 - (n : ℝ)⁻¹) :=
    eq_of_forall_ge_iff fun x ↦ by
      rw [renewalQuantile_def, hcdf.genInvCdf_le_iff hu.1 hu.2,
        Measure.quantile_le_iff _ hu.1 hu.2]
  rw [heq_q, TauCeti.Probability.quantile_paretoMeasure one_pos one_pos hu]
  simp [sub_sub_cancel, Real.rpow_neg_one]

/-- Integrated slowly varying factor of `1`: `logSlowVar (fun _ ↦ 1) x = log x` for `0 < x`. -/
theorem logSlowVar_const_one {x : ℝ} (hx : 0 < x) :
    logSlowVar (fun _ ↦ 1) x = Real.log x := by
  have hzero : (0 : ℝ) ∉ Set.uIcc 1 x := fun h0 ↦ by
    rcases le_total 1 x with h1x | hx1
    · rw [Set.uIcc_of_le h1x, Set.mem_Icc] at h0; linarith [h0.1]
    · rw [Set.uIcc_of_ge hx1, Set.mem_Icc] at h0; linarith [h0.1]
  rw [logSlowVar_def, integral_one_div hzero, div_one]

/-- Expected harmonic mean of i.i.d. `Unif(0, 1)` random variables:
`(log n) * 𝔼[n / (U₁⁻¹ + ⋯ + U_n⁻¹)] → 1` as `n → ∞`. -/
theorem tendsto_log_mul_integral_harmonic_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : ℕ → Ω → ℝ}
    (hindep : iIndepFun U P)
    (hlaw : ∀ j, HasLaw (U j) (volume.restrict (Set.Ioo (0 : ℝ) 1)) P) :
    Tendsto (fun n : ℕ ↦
      Real.log (n : ℝ) * ∫ ω, (n : ℝ) / (∑ j ∈ Finset.range n, (U j ω)⁻¹) ∂P)
      atTop (𝓝 1) := by
  let _ := hindep.isProbabilityMeasure
  let U' : ℕ → Ω → ℝ := fun j ↦ (hlaw j).aemeasurable.mk (U j)
  have hU'_ae (j : ℕ) : U' j =ᵐ[P] U j := (hlaw j).aemeasurable.ae_eq_mk.symm
  let Δ : ℕ → Ω → ℝ := fun j ω ↦ (U' j ω)⁻¹
  have hindep_Δ : iIndepFun Δ P :=
    (hindep.congr fun j ↦ (hU'_ae j).symm).comp (fun _ x ↦ x⁻¹) (fun _ ↦ measurable_inv)
  have hΔ_meas (j : ℕ) : Measurable (Δ j) := measurable_inv.comp (hlaw j).aemeasurable.measurable_mk
  have hlaw_Δ (j : ℕ) : HasLaw (Δ j) (paretoMeasure 1 1) P :=
    hasLaw_inv_uniform_Ioo ((hlaw j).congr (hU'_ae j))
  have hnot : ¬ Integrable id (paretoMeasure 1 1) :=
    TauCeti.Probability.not_integrable_id_paretoMeasure one_pos one_pos le_rfl
  have hsupp : (paretoMeasure 1 1) (Set.Iio 1) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    exact (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 1).mono fun _ (hy : 1 ≤ _) ↦ not_lt.mpr hy
  have hlim := tendsto_integral_inv_renewalWalk_alpha_one
    hindep_Δ hΔ_meas hlaw_Δ hasHeavyTail_paretoMeasure_one hnot hsupp
  refine hlim.congr' ?_; filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [renewalQuantile_paretoMeasure_one hn, logSlowVar_const_one hn_pos, ← integral_const_mul]
  have hall := (ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr fun j _ ↦ hU'_ae j
  refine integral_congr_ae (hall.mono fun ω hω ↦ ?_)
  have hsum_eq : renewalWalk Δ n ω = ∑ j ∈ Finset.range n, (U j ω)⁻¹ := by
    rw [renewalWalk_def]; exact Finset.sum_congr rfl fun j hj ↦ by dsimp only [Δ]; rw [hω j hj]
  dsimp only; rw [hsum_eq]; field_simp [hn_pos.ne', hlog_pos.ne']

end HarmonicMeanUniform

end Papers.arxiv_2409_09498

end

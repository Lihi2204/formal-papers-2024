module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Hao Ling, Jonathan Scarlett, "Exact
   Error Exponents of Concatenated Codes for DNA Storage", arXiv:2409.01223,
   https://arxiv.org/abs/2409.01223, DOI: https://doi.org/10.1109/tit.2025.3581559. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BallsAndBins.Asymptotics
public import PaperLib.Probability.Combinatorics.BallsAndBins.Concentration
public import PaperLib.Probability.Combinatorics.BallsAndBins.Defs
public import PaperLib.Probability.Combinatorics.BallsAndBins.Poisson
public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Papers.arxiv_2409_01223.Models

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# Balls-and-Bins Exponents and Genie-Aided Converse for DNA Storage

This module formalizes the balls-and-bins error-exponent characterization, Poisson sampling model
comparison, and genie-aided converse bounds from Ling and Scarlett (`arXiv:2409.01223`) under
standard Lean axioms:

1. **Multinomial balls-and-bins characterization and Poisson comparison**:
   - Measure/PMF bridge between `sampleLaw N (uniformFinPMF hM)` and
     `ProbabilityTheory.ballsBinsLeProb N M K`, plus `((K : ℝ) / M) ^ N ≤ ballsBinsLeProb N M K`;
   - Exact rate function `ballsBins_rate_characterization` (`f(c, δ)`), interval probability gap
     `ballsBinsLeProb_sub_omega_inv_M` (`Ω(1 / M)`), large-coverage and low-occupancy asymptotics,
     positivity threshold `δ < 1 - exp(-c)`, and strict separation from the Poisson sampling
     exponent `InformationTheory.binaryKLDiv (1 - δ) (Real.exp (-c))`.
2. **Genie partial frequency vector and Markov sufficiency**:
   - Partial frequency vector `partialFreqVec A y`, support `partialFreqSupp v`, and Markov
     simulation kernel `genieSimKernel` reproducing the noiseless sampling output law from `v`
     alone without knowledge of the transmitted message `m`;
   - Yao/MAP reduction to deterministic genie decoders `g : (Fin Q → ℕ) → Fin J` and tagged
     molecule occupancy domination `P(‖v‖₀ ≤ K | m) ≥ ballsBinsLeProb N M K`.
3. **Counting valid genie vectors and non-asymptotic / constant-rate converse bounds**:
   - Finite set `validGenieVecFinset Q M K` of valid genie vectors, cumulative-sum injection into
     `Finset (Fin M)` bounding each support fiber by `2 ^ M`, binomial-sum upper bounds,
     non-asymptotic genie converse bounds, and constant-rate asymptotic converse bounds.

## Main declarations

- `Papers.arxiv_2409_01223.sampleLaw_uniform_occupiedBinCount_le`,
  `Papers.arxiv_2409_01223.div_pow_le_ballsBinsLeProb`,
  `Papers.arxiv_2409_01223.ballsBins_rate_characterization`,
  `Papers.arxiv_2409_01223.ballsBinsLeProb_sub_omega_inv_M`,
  `Papers.arxiv_2409_01223.ballsBinsRate_large_coverage`,
  `Papers.arxiv_2409_01223.ballsBinsRate_small_delta`,
  `Papers.arxiv_2409_01223.ballsBinsRate_pos_iff_lt`,
  `Papers.arxiv_2409_01223.poisson_vs_multinomial_comparison`.
- `Papers.arxiv_2409_01223.partialFreqVec`,
  `Papers.arxiv_2409_01223.partialFreqSupp`,
  `Papers.arxiv_2409_01223.genieSimKernel`,
  `Papers.arxiv_2409_01223.genieSimKernel_bind_eq_noiseless_outputLaw`,
  `Papers.arxiv_2409_01223.validGenieVecFinset`,
  `Papers.arxiv_2409_01223.card_validGenieVecFinset_le`,
  `Papers.arxiv_2409_01223.genie_converse_optErrProb`,
  `Papers.arxiv_2409_01223.genie_converse_avgErrProb_concat`,
  `Papers.arxiv_2409_01223.tendsto_genie_valid_ratio_zero`,
  `Papers.arxiv_2409_01223.constant_rate_converse_optErrProb`,
  `Papers.arxiv_2409_01223.constant_rate_converse_concat_uniform`.

## Source correspondence

- `isit_part.tex` (`arXiv:2409.01223`):
  - `\label{sec:balls_bins}`,
    `\label{eq:lim_delta_small}`: `ballsBins_rate_characterization`,
    `ballsBinsRate_large_coverage`, `ballsBinsRate_small_delta`, `ballsBinsRate_pos_iff_lt`.
  - `\label{sec:poisson}`, `\label{fig:poisson_vs_multinomial}`:
    `poisson_vs_multinomial_comparison`.
  - `\label{sec:conv_isit}`, `\label{eq:pe_w_bound}`: `partialFreqVec`, `genieSimKernel`,
    `validGenieVecFinset`, `card_validGenieVecFinset_le`, `genie_converse_optErrProb`,
    `tendsto_genie_valid_ratio_zero`, `constant_rate_converse_optErrProb`.
- `appendix.tex` (`arXiv:2409.01223`):
  - `\label{app:balls_bins_pf}`, `\label{eq:p_lower_1m}`:
    `ballsBinsLeProb_sub_omega_inv_M_of_bdd_err`, `ballsBinsLeProb_sub_omega_inv_M`.

## Formalization Notes

None in these sections.
-/

public section

namespace Papers.arxiv_2409_01223

open Asymptotics Filter InformationTheory MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Finset NNReal Topology

private lemma sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (P : PMF α) :
    ∑ a : α, (P a).toReal = 1 := by
  have h1 : ∑ a : α, P a = 1 :=
    (tsum_fintype (L := SummationFilter.unconditional α) (fun a ↦ P a)).symm.trans P.tsum_coe
  rw [← ENNReal.toReal_sum fun a _ ↦ PMF.apply_ne_top P a, h1, ENNReal.toReal_one]

private lemma eventually_le_mul_natCast {a b : ℝ} (hb : 0 < b) :
    ∀ᶠ M : ℕ in atTop, a ≤ b * (M : ℝ) := by
  filter_upwards [eventually_ge_atTop ⌈a / b⌉₊] with M hM
  linarith [(div_le_iff₀ hb).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hM))]

private lemma eventually_le_mul_log_natCast {a b : ℝ} (hb : 0 < b) :
    ∀ᶠ M : ℕ in atTop, a ≤ b * Real.log (M : ℝ) := by
  have hlog : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (eventually_ge_atTop (a / b))] with M hM
  linarith [(div_le_iff₀ hb).mp hM]

/-! ### 1. Balls-and-Bins Exponents, Interval Gap Lemma, and Poisson Comparison -/

section BallsAndBins

/-- Under `sampleLaw N (uniformFinPMF hM)`, the probability that at most `K` distinct indices are
sampled equals `ProbabilityTheory.ballsBinsLeProb N M K`. -/
theorem sampleLaw_uniform_occupiedBinCount_le {M : ℕ} (hM : 0 < M) (N K : ℕ) :
    (sampleLaw N (uniformFinPMF hM)).toMeasure.real
        {s : Fin N → Fin M | occupiedBinCount s ≤ K} =
      ballsBinsLeProb N M K := by
  rw [sampleLaw_uniform_toMeasure hM N, Measure.real, ballsBinsLeProb_def]

/-- Finite-sum form of the uniform sampling occupancy probability. -/
theorem sum_sampleLaw_uniform_occupiedBinCount_le {M : ℕ} (hM : 0 < M) (N K : ℕ) :
    (∑ s : Fin N → Fin M with occupiedBinCount s ≤ K,
      (sampleLaw N (uniformFinPMF hM) s).toReal) = ballsBinsLeProb N M K := by
  rw [← sampleLaw_uniform_occupiedBinCount_le hM N K, Measure.real]
  have hset : {s : Fin N → Fin M | occupiedBinCount s ≤ K} =
      ((Finset.univ.filter fun s : Fin N → Fin M ↦ occupiedBinCount s ≤ K :
        Finset (Fin N → Fin M)) : Set (Fin N → Fin M)) := by ext s; simp
  rw [hset, PMF.toMeasure_apply_finset, ENNReal.toReal_sum fun s _ ↦ PMF.apply_ne_top _ s]

/-- Sampling only among the first `K` of `M` indices occurs with probability `(K / M) ^ N`, lower
bounding `ballsBinsLeProb N M K` whenever `0 < M` and `K ≤ M`. -/
theorem div_pow_le_ballsBinsLeProb {N M K : ℕ} (hM : 0 < M) (hKM : K ≤ M) :
    ((K : ℝ) / (M : ℝ)) ^ N ≤ ballsBinsLeProb N M K := by
  classical
  rw [ballsBinsLeProb_eq_card_div hM, div_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let emb : (Fin N → Fin K) ↪ (Fin N → Fin M) :=
    ⟨fun g r ↦ Fin.castLE hKM (g r), fun _ _ h ↦
      funext fun r ↦ Fin.castLE_injective hKM (congrFun h r)⟩
  have hsub : Finset.univ.map emb ⊆
      Finset.univ.filter (fun f : Fin N → Fin M ↦ occupiedBinCount f ≤ K) := by
    intro f hf
    obtain ⟨g, _, rfl⟩ := Finset.mem_map.mp hf
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [occupiedBinCount_def]
    have himg : Finset.univ.image (emb g) ⊆ Finset.univ.map (Fin.castLEEmb hKM) := by
      intro b hb
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_map.mpr ⟨g r, Finset.mem_univ _, rfl⟩
    exact (Finset.card_le_card himg).trans_eq (by simp)
  exact_mod_cast (show K ^ N = (Finset.univ.map emb).card by simp).le.trans
    (Finset.card_le_card hsub)

/-- Whenever `0 < M` and `1 ≤ K`, `ballsBinsLeProb N M K` is strictly positive. -/
theorem ballsBinsLeProb_pos_of_one_le {N M K : ℕ} (hM : 0 < M) (hK : 1 ≤ K) :
    0 < ballsBinsLeProb N M K := by
  have h1 : ((1 : ℝ) / (M : ℝ)) ^ N ≤ ballsBinsLeProb N M 1 := by
    simpa using div_pow_le_ballsBinsLeProb (N := N) hM (K := 1) hM
  exact (pow_pos (div_pos one_pos (Nat.cast_pos.mpr hM)) N).trans_le
    (h1.trans (ballsBinsLeProb_mono hK))

/-- Characterization of the balls-and-bins error exponent `f(c, δ)` (`ballsBinsRate c δ`):
for all `c > 0` and `δ ∈ (0, 1)`, the normalized negative log-probability converges to
`ballsBinsRate c δ` (both for canonical floor sequences and arbitrary integer sequences
`N M / M → c`, `K M / M → δ`), `δ ↦ ballsBinsRate c δ` is continuous on `(0, 1)`, for
`δ ≤ 1 - exp(-c)` there is a unique `r ∈ (δ, 1]` solving `1 - exp(-c / r) = δ / r` giving
`ballsBinsRate c δ = -c * log r - H₂(δ) + r * H₂(δ / r)`, and for `δ > 1 - exp(-c)` we have
`ballsBinsRate c δ = 0`. -/
theorem ballsBins_rate_characterization {c δ : ℝ} (hc : 0 < c) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto
      (fun M : ℕ ↦
        -(1 / (M : ℝ)) * Real.log (ballsBinsLeProb ⌊c * (M : ℝ)⌋₊ M ⌊δ * (M : ℝ)⌋₊))
      atTop (𝓝 (ballsBinsRate c δ)) ∧
    (∀ N K : ℕ → ℕ,
      Tendsto (fun M : ℕ ↦ (N M : ℝ) / (M : ℝ)) atTop (𝓝 c) →
      Tendsto (fun M : ℕ ↦ (K M : ℝ) / (M : ℝ)) atTop (𝓝 δ) →
      Tendsto (fun M : ℕ ↦ -(1 / (M : ℝ)) * Real.log (ballsBinsLeProb (N M) M (K M)))
        atTop (𝓝 (ballsBinsRate c δ))) ∧
    ContinuousOn (ballsBinsRate c) (Set.Ioo (0 : ℝ) 1) ∧
    (δ ≤ 1 - Real.exp (-c) →
      (∃! r : ℝ, r ∈ Set.Ioc δ 1 ∧ 1 - Real.exp (-c / r) = δ / r) ∧
      ballsBinsRate c δ =
        -c * Real.log (ballsBinsRateParam c δ) - Real.binEntropy δ +
          ballsBinsRateParam c δ * Real.binEntropy (δ / ballsBinsRateParam c δ)) ∧
    (1 - Real.exp (-c) < δ → ballsBinsRate c δ = 0) :=
  ⟨tendsto_neg_div_log_ballsBinsLeProb_floor hc hδ,
    fun _ _ hN hK ↦ tendsto_neg_div_log_ballsBinsLeProb hc hδ hN hK,
    continuousOn_ballsBinsRate_right hc,
    fun hle ↦ ⟨existsUnique_ballsBinsRateParam hc hδ.1 hle, ballsBinsRate_of_le hle⟩,
    fun hgt ↦ ballsBinsRate_of_gt hgt⟩

private lemma tendsto_div_of_abs_sub_le {a B : ℝ} {S : ℕ → ℕ}
    (hS : ∀ᶠ M : ℕ in atTop, |(S M : ℝ) - a * (M : ℝ)| ≤ B) :
    Tendsto (fun M : ℕ ↦ (S M : ℝ) / (M : ℝ)) atTop (𝓝 a) := by
  have hB0 : Tendsto (fun M : ℕ ↦ |B| / (M : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := |B|)).div_atTop tendsto_natCast_atTop_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hB0
  filter_upwards [hS, eventually_ge_atTop (1 : ℕ)] with M hSM hM1
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  rw [Real.norm_eq_abs, show (S M : ℝ) / (M : ℝ) - a = ((S M : ℝ) - a * (M : ℝ)) / (M : ℝ) by
    field_simp [hMpos.ne'], abs_div, abs_of_pos hMpos]
  exact div_le_div_of_nonneg_right (hSM.trans (le_abs_self B)) hMpos.le

/-- General bounded-rounding interval occupancy gap (`Ω(1 / M)`): for `0 < c`,
`0 < δ ≤ 1 - e^{-c}`, `0 < ε`, `r = ballsBinsRateParam c δ`, and integer sequences
`N M₀ K K' : ℕ → ℕ` within `O(1)` of `c M`, `r M`, `δ M`, and `(δ - ε) M`, the probability of
occupying in `(K' M, K M]` of `M₀ M` bins after `N M` throws is eventually `≥ C₀ / M` (`C₀ > 0`).
-/
theorem ballsBinsLeProb_sub_omega_inv_M_of_bdd_err {c δ ε B : ℝ} {N M₀ K K' : ℕ → ℕ}
    (hc : 0 < c) (hδ0 : 0 < δ) (hδ : δ ≤ 1 - Real.exp (-c))
    (hε0 : 0 < ε) (hB : 0 ≤ B)
    (hN : ∀ᶠ M : ℕ in atTop, |(N M : ℝ) - c * (M : ℝ)| ≤ B)
    (hM₀ : ∀ᶠ M : ℕ in atTop, |(M₀ M : ℝ) - ballsBinsRateParam c δ * (M : ℝ)| ≤ B)
    (hK : ∀ᶠ M : ℕ in atTop, |(K M : ℝ) - δ * (M : ℝ)| ≤ B)
    (hK' : ∀ᶠ M : ℕ in atTop, (K' M : ℝ) ≤ (δ - ε) * (M : ℝ) + B) :
    ∃ C₀ > 0, ∀ᶠ M : ℕ in atTop,
      C₀ / (M : ℝ) ≤
        ballsBinsLeProb (N M) (M₀ M) (K M) - ballsBinsLeProb (N M) (M₀ M) (K' M) := by
  set r : ℝ := ballsBinsRateParam c δ
  have hr_Ioc : r ∈ Set.Ioc δ 1 := ballsBinsRateParam_mem_Ioc hc hδ0 hδ
  have hr_pos : 0 < r := hδ0.trans hr_Ioc.1
  have hr_sub : 0 < r - δ := sub_pos.mpr hr_Ioc.1
  have hspec : 1 - Real.exp (-c / r) = δ / r := ballsBinsRateParam_spec hc hδ0 hδ
  have hocc : ballsBinsOccEq c r = δ := ballsBinsOccEq_ballsBinsRateParam hc hδ0 hδ
  set B₁ : ℝ := B + 1
  set d : ℕ := ⌈B₁ * c / r + 2 * r * B₁ / (r - δ) + B₁⌉₊
  set C₀ : ℝ := (1 : ℝ) / (2 * (δ + B₁ + 1)) * (δ / (2 * r)) ^ d
  refine ⟨C₀, by positivity, ?_⟩
  have hN_lim := tendsto_div_of_abs_sub_le hN
  have hM₀_lim := tendsto_div_of_abs_sub_le hM₀
  have hK_lim := tendsto_div_of_abs_sub_le hK
  have hKM₀_lim : Tendsto (fun M : ℕ ↦ (K M : ℝ) / (M₀ M : ℝ)) atTop (𝓝 (δ / r)) :=
    (hK_lim.div hM₀_lim hr_pos.ne').congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM1
      dsimp only [Pi.div_apply]; field_simp [(Nat.cast_ne_zero.mpr (by omega) : (M : ℝ) ≠ 0)])
  have hNM₀_lim : Tendsto (fun M : ℕ ↦ (N M : ℝ) / (M₀ M : ℝ)) atTop (𝓝 (c / r)) :=
    (hN_lim.div hM₀_lim hr_pos.ne').congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM1
      dsimp only [Pi.div_apply]; field_simp [(Nat.cast_ne_zero.mpr (by omega) : (M : ℝ) ≠ 0)])
  have hmean_lim : Tendsto
      (fun M : ℕ ↦ (M₀ M : ℝ) * (1 - Real.exp (-((N M : ℝ) / (M₀ M : ℝ)))) / (M : ℝ))
      atTop (𝓝 δ) := by
    have h1 := hM₀_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (Real.continuous_exp.continuousAt.tendsto.comp hNM₀_lim.neg))
    rw [show r * (1 - Real.exp (-(c / r))) = δ by
      rw [← neg_div, ← ballsBinsOccEq_def, hocc]] at h1
    exact h1.congr fun M ↦ by dsimp only [Function.comp_apply]; ring
  have hB_div0 : Tendsto (fun M : ℕ ↦ B / (M : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := B)).div_atTop tendsto_natCast_atTop_atTop
  have hgap : ∀ᶠ M : ℕ in atTop,
      ε / 2 * (M : ℝ) ≤ (M₀ M : ℝ) * (1 - Real.exp (-((N M : ℝ) / (M₀ M : ℝ)))) - (K' M : ℝ) := by
    filter_upwards [hmean_lim.eventually (Ioi_mem_nhds (by linarith : δ - ε / 4 < δ)),
      hB_div0.eventually (Iio_mem_nhds (by positivity : 0 < ε / 4)), hK',
      eventually_ge_atTop (1 : ℕ)] with M hm hBm hK'M hM1
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    linarith [(lt_div_iff₀ hMpos).mp hm, (div_lt_iff₀ hMpos).mp hBm]
  set α : ℝ := ε ^ 2 / (4 * c)
  have hα : 0 < α := by positivity
  have hexp_small : ∀ᶠ M : ℕ in atTop, Real.exp (-α * (M : ℝ)) ≤ C₀ / (M : ℝ) := by
    have h1 : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    have hM_exp : Tendsto (fun M : ℕ ↦ (M : ℝ) * Real.exp (-α * (M : ℝ))) atTop (𝓝 0) := by
      have h := (h1.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hα)).const_mul (1 / α)
      simp only [mul_zero] at h
      refine h.congr fun M ↦ ?_
      rw [Function.comp_apply, show -(α * (M : ℝ)) = -α * (M : ℝ) by ring]; field_simp [hα.ne']
    filter_upwards [hM_exp.eventually (Iio_mem_nhds (by positivity : 0 < C₀)),
      eventually_ge_atTop (1 : ℕ)] with M hM hM1
    rw [le_div_iff₀ (Nat.cast_pos.mpr hM1), mul_comm]; exact hM.le
  have hKM₀_gt : ∀ᶠ M : ℕ in atTop, δ / (2 * r) ≤ (K M : ℝ) / (M₀ M : ℝ) := by
    have hlt : δ / (2 * r) < δ / r := by rw [div_lt_div_iff₀ (by positivity) hr_pos]; nlinarith
    filter_upwards [hKM₀_lim.eventually (Ioi_mem_nhds hlt)] with _ hM using hM.le
  have hKM₀_lt1 : ∀ᶠ M : ℕ in atTop, (K M : ℝ) / (M₀ M : ℝ) < 1 :=
    hKM₀_lim.eventually (Iio_mem_nhds ((div_lt_one hr_pos).mpr hr_Ioc.1))
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_le_mul_natCast (a := B + 2) hr_pos,
    eventually_le_mul_natCast (a := B + d + 1) hc, eventually_le_mul_natCast (a := 2 * B₁) hδ0,
    eventually_le_mul_natCast (a := 2 * B₁ * r) (mul_pos hc hr_sub),
    eventually_le_mul_natCast (a := 2 * B) hr_sub, eventually_le_mul_natCast (a := B) hc,
    hN, hM₀, hK, hgap, hexp_small, hKM₀_gt, hKM₀_lt1]
    with M hM1 hMr1 hMc1 hMδ hMrc hMrd hMBc hNM hM₀M hKM hgapM hexpM hKM₀_ge hKM₀_lt
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hNM_b := abs_sub_le_iff.mp hNM
  have hM₀M_b := abs_sub_le_iff.mp hM₀M
  have hKM_b := abs_sub_le_iff.mp hKM
  have hM₀_ge2R : (2 : ℝ) ≤ (M₀ M : ℝ) := by linarith
  have hM₀_2 : 2 ≤ M₀ M := by exact_mod_cast hM₀_ge2R
  have hM₀pos : (0 : ℝ) < M₀ M := by linarith
  have hM₀_sub_pos : 0 < (M₀ M : ℝ) - 1 := by linarith
  have hNd : d + 1 ≤ N M := by
    have : (d + 1 : ℝ) ≤ (N M : ℝ) := by linarith
    exact_mod_cast this
  have hNpos : (0 : ℝ) < N M := Nat.cast_pos.mpr (by omega)
  have hKM_le_M₀ : K M ≤ M₀ M := by
    have : (K M : ℝ) ≤ (M₀ M : ℝ) := by linarith
    exact_mod_cast this
  set N₀ : ℕ := N M - d
  have hN₀_le : N₀ ≤ N M := Nat.sub_le (N M) d
  have hN_sub_N₀ : N M - N₀ = d := Nat.sub_sub_self (by omega)
  have hKM₀_lb : δ / r - 2 * B₁ / (r * (M : ℝ)) ≤ (K M : ℝ) / (M₀ M : ℝ) := by
    have hnn : 0 ≤ δ / r - 2 * B₁ / (r * (M : ℝ)) := by
      rw [sub_nonneg, div_le_div_iff₀ (mul_pos hr_pos hMpos) hr_pos]; nlinarith
    rw [le_div_iff₀ hM₀pos]
    calc
      (δ / r - 2 * B₁ / (r * (M : ℝ))) * (M₀ M : ℝ)
        ≤ (δ / r - 2 * B₁ / (r * (M : ℝ))) * (r * (M : ℝ) + B) :=
          mul_le_mul_of_nonneg_left (by linarith) hnn
      _ = δ * (M : ℝ) + B * (δ / r) - 2 * B₁ - 2 * B₁ * B / (r * (M : ℝ)) := by
          field_simp [hr_pos.ne', hMpos.ne']; ring
      _ ≤ (K M : ℝ) := by
          have hBdr : B * (δ / r) ≤ B :=
            mul_le_of_le_one_right hB ((div_le_one hr_pos).mpr hr_Ioc.1.le)
          have hqnn : 0 ≤ 2 * B₁ * B / (r * (M : ℝ)) := by positivity
          linarith [show B₁ = B + 1 from rfl]
  have h1_sub_dr : 0 < 1 - δ / r := sub_pos.mpr ((div_lt_one hr_pos).mpr hr_Ioc.1)
  have h1_sub_KM₀ : 0 < 1 - (K M : ℝ) / (M₀ M : ℝ) := sub_pos.mpr hKM₀_lt
  have hlog_dr : -Real.log (1 - δ / r) = c / r := by
    rw [show 1 - δ / r = Real.exp (-c / r) by linarith, Real.log_exp]; ring
  have hlog_lb :
      c / r - 2 * B₁ / ((r - δ) * (M : ℝ)) ≤ -Real.log (1 - (K M : ℝ) / (M₀ M : ℝ)) := by
    have hlu := Real.log_le_sub_one_of_pos (div_pos h1_sub_KM₀ h1_sub_dr)
    rw [Real.log_div h1_sub_KM₀.ne' h1_sub_dr.ne',
      show (1 - (K M : ℝ) / (M₀ M : ℝ)) / (1 - δ / r) - 1 =
        (δ / r - (K M : ℝ) / (M₀ M : ℝ)) / (1 - δ / r) by field_simp [h1_sub_dr.ne']; ring] at hlu
    have hdiv_le := div_le_div_of_nonneg_right
      (by linarith : δ / r - (K M : ℝ) / (M₀ M : ℝ) ≤ 2 * B₁ / (r * (M : ℝ))) h1_sub_dr.le
    rw [show (2 * B₁ / (r * (M : ℝ))) / (1 - δ / r) = 2 * B₁ / ((r - δ) * (M : ℝ)) by
      field_simp [hr_pos.ne', hMpos.ne', hr_sub.ne']] at hdiv_le
    linarith
  have hfac_nn : 0 ≤ c / r - 2 * B₁ / ((r - δ) * (M : ℝ)) := by
    rw [sub_nonneg, div_le_div_iff₀ (mul_pos hr_sub hMpos) hr_pos]; linarith
  have hN₀_bound : (N₀ : ℝ) ≤ ((M₀ M : ℝ) - 1) * (-Real.log (1 - (K M : ℝ) / (M₀ M : ℝ))) := by
    have hd_ge : B₁ * c / r + 2 * r * B₁ / (r - δ) + B₁ ≤ (d : ℝ) := Nat.le_ceil _
    have hN₀_eq : (N₀ : ℝ) = (N M : ℝ) - (d : ℝ) := by exact_mod_cast Nat.cast_sub (by omega)
    have hprod_ge : (r * (M : ℝ) - B₁) * (c / r - 2 * B₁ / ((r - δ) * (M : ℝ))) ≤
        ((M₀ M : ℝ) - 1) * (-Real.log (1 - (K M : ℝ) / (M₀ M : ℝ))) :=
      mul_le_mul (by linarith [show B₁ = B + 1 from rfl]) hlog_lb hfac_nn hM₀_sub_pos.le
    have hexpand : (r * (M : ℝ) - B₁) * (c / r - 2 * B₁ / ((r - δ) * (M : ℝ))) =
        c * (M : ℝ) - (B₁ * c / r + 2 * r * B₁ / (r - δ)) +
          2 * B₁ ^ 2 / ((r - δ) * (M : ℝ)) := by
      field_simp [hr_pos.ne', hr_sub.ne', hMpos.ne']; ring
    linarith [show 0 ≤ 2 * B₁ ^ 2 / ((r - δ) * (M : ℝ)) by positivity,
      show B₁ = B + 1 from rfl]
  have hmarkov_cond :
      (M₀ M : ℝ) * (1 - Real.exp (-(N₀ : ℝ) / ((M₀ M : ℝ) - 1))) ≤ (K M : ℝ) := by
    have hdiv_le : (N₀ : ℝ) / ((M₀ M : ℝ) - 1) ≤ -Real.log (1 - (K M : ℝ) / (M₀ M : ℝ)) :=
      (div_le_iff₀' hM₀_sub_pos).mpr hN₀_bound
    have hexp_ge : 1 - (K M : ℝ) / (M₀ M : ℝ) ≤ Real.exp (-(N₀ : ℝ) / ((M₀ M : ℝ) - 1)) := by
      rw [← Real.exp_log h1_sub_KM₀]; exact Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    exact (le_div_iff₀' hM₀pos).mp (by linarith)
  have hK'_cond : (K' M : ℝ) ≤ (M₀ M : ℝ) * (1 - Real.exp (-(N M : ℝ) / (M₀ M : ℝ))) := by
    rw [neg_div]; linarith [show 0 ≤ ε / 2 * (M : ℝ) by positivity]
  have hsub_ge := sub_ballsBinsLeProb_ge_of_exp_le hM₀_2 hN₀_le hKM_le_M₀ hmarkov_cond hK'_cond
  rw [hN_sub_N₀] at hsub_ge
  have hterm1 : 2 * C₀ / (M : ℝ) ≤
      (1 : ℝ) / ((K M : ℝ) + 1) * ((K M : ℝ) / (M₀ M : ℝ)) ^ d := by
    have hK_le : (K M : ℝ) + 1 ≤ (δ + B₁ + 1) * (M : ℝ) := by
      have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      have hBM : B + 1 ≤ (B₁ + 1) * (M : ℝ) :=
        (by linarith [show B₁ = B + 1 from rfl] : B + 1 ≤ B₁ + 1).trans
          (le_mul_of_one_le_right (a := B₁ + 1) (by positivity) h1)
      linarith [hKM_b.2, show (δ + B₁ + 1) * (M : ℝ) = δ * (M : ℝ) + (B₁ + 1) * (M : ℝ) by ring]
    calc
      2 * C₀ / (M : ℝ) = (1 : ℝ) / ((δ + B₁ + 1) * (M : ℝ)) * (δ / (2 * r)) ^ d := by
        dsimp only [C₀]; field_simp [hMpos.ne']
      _ ≤ (1 : ℝ) / ((K M : ℝ) + 1) * ((K M : ℝ) / (M₀ M : ℝ)) ^ d :=
        mul_le_mul (one_div_le_one_div_of_le (by positivity) hK_le)
          (pow_le_pow_left₀ (by positivity) hKM₀_ge d) (by positivity) (by positivity)
  have hterm2 :
      Real.exp (-2 * ((M₀ M : ℝ) * (1 - Real.exp (-(N M : ℝ) / (M₀ M : ℝ))) - (K' M : ℝ)) ^ 2 /
        (N M : ℝ)) ≤ Real.exp (-α * (M : ℝ)) := by
    rw [Real.exp_le_exp]
    have hsq : (ε / 2 * (M : ℝ)) ^ 2 ≤
        ((M₀ M : ℝ) * (1 - Real.exp (-(N M : ℝ) / (M₀ M : ℝ))) - (K' M : ℝ)) ^ 2 := by
      rw [neg_div]; exact pow_le_pow_left₀ (by positivity) hgapM 2
    have h1 : α * (M : ℝ) ≤
        2 * ((M₀ M : ℝ) * (1 - Real.exp (-(N M : ℝ) / (M₀ M : ℝ))) - (K' M : ℝ)) ^ 2 /
          (N M : ℝ) := by
      rw [le_div_iff₀ hNpos]
      calc
        α * (M : ℝ) * (N M : ℝ) ≤ α * (M : ℝ) * (2 * c * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * (ε / 2 * (M : ℝ)) ^ 2 := by dsimp only [α]; field_simp [hc.ne']; ring
        _ ≤ 2 * ((M₀ M : ℝ) * (1 - Real.exp (-(N M : ℝ) / (M₀ M : ℝ))) - (K' M : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by norm_num)
    linarith [show -2 * ((M₀ M : ℝ) * (1 - Real.exp (-(N M : ℝ) / (M₀ M : ℝ))) - (K' M : ℝ)) ^ 2 /
        (N M : ℝ) = -(2 * ((M₀ M : ℝ) * (1 - Real.exp (-(N M : ℝ) / (M₀ M : ℝ))) -
          (K' M : ℝ)) ^ 2 / (N M : ℝ)) by ring]
  linarith [hsub_ge, hterm1, hterm2, hexpM,
    show 2 * C₀ / (M : ℝ) - C₀ / (M : ℝ) = C₀ / (M : ℝ) by ring]

/-- Appendix A interval probability lemma (`p(N, M₀, K) - p(N, M₀, K - ε M) = Ω(1 / M)`):
for `0 < c`, `0 < δ ≤ 1 - exp(-c)`, `0 < ε < δ`, and `r = ballsBinsRateParam c δ`, there exists
`C₀ > 0` such that eventually `C₀ / M ≤ ballsBinsLeProb ⌊c M⌋₊ ⌊r M⌋₊ ⌊δ M⌋₊ -
ballsBinsLeProb ⌊c M⌋₊ ⌊r M⌋₊ ⌊(δ - ε) M⌋₊`. -/
theorem ballsBinsLeProb_sub_omega_inv_M {c δ ε : ℝ} (hc : 0 < c) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 - Real.exp (-c)) (hε0 : 0 < ε) (hεδ : ε < δ) :
    let r := ballsBinsRateParam c δ
    ∃ C₀ > 0, ∀ᶠ M : ℕ in atTop,
      C₀ / (M : ℝ) ≤
        ballsBinsLeProb ⌊c * (M : ℝ)⌋₊ ⌊r * (M : ℝ)⌋₊ ⌊δ * (M : ℝ)⌋₊ -
          ballsBinsLeProb ⌊c * (M : ℝ)⌋₊ ⌊r * (M : ℝ)⌋₊ ⌊(δ - ε) * (M : ℝ)⌋₊ := by
  have hfl {a : ℝ} (ha : 0 ≤ a) : ∀ M : ℕ, |(⌊a * (M : ℝ)⌋₊ : ℝ) - a * (M : ℝ)| ≤ 1 := fun M ↦
    abs_sub_le_iff.mpr ⟨by linarith [Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg M))],
      by linarith [Nat.lt_floor_add_one (a * (M : ℝ))]⟩
  have hr0 : 0 ≤ ballsBinsRateParam c δ :=
    (hδ0.trans (ballsBinsRateParam_mem_Ioc hc hδ0 hδ).1).le
  exact ballsBinsLeProb_sub_omega_inv_M_of_bdd_err hc hδ0 hδ hε0 zero_le_one
    (Filter.Eventually.of_forall (hfl hc.le)) (Filter.Eventually.of_forall (hfl hr0))
    (Filter.Eventually.of_forall (hfl hδ0.le)) (Filter.Eventually.of_forall fun M ↦
      (Nat.floor_le (mul_nonneg (sub_pos.mpr hεδ).le (Nat.cast_nonneg M))).trans (by linarith))

/-- Large-coverage (`c → ∞`) regime for fixed `δ ∈ (0, 1)`:
`ballsBinsRate c δ - c * log (1 / δ) = O(1)` and converges to `-Real.binEntropy δ`. -/
theorem ballsBinsRate_large_coverage {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (fun c : ℝ ↦ ballsBinsRate c δ - c * Real.log (1 / δ)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) ∧
    Tendsto (fun c : ℝ ↦ ballsBinsRate c δ - c * Real.log (1 / δ))
      atTop (𝓝 (-Real.binEntropy δ)) :=
  ⟨isBigO_ballsBinsRate_sub_large_load hδ, tendsto_ballsBinsRate_sub_large_load hδ⟩

/-- Low-occupancy (`δ → 0⁺`) regime for fixed `c > 0`:
`ballsBinsRate c δ - c * log (1 / δ) → 0` and `ballsBinsRate c δ → +∞`. -/
theorem ballsBinsRate_small_delta {c : ℝ} (hc : 0 < c) :
    Tendsto (fun δ : ℝ ↦ ballsBinsRate c δ - c * Real.log (1 / δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (ballsBinsRate c) (𝓝[>] (0 : ℝ)) atTop :=
  ⟨tendsto_ballsBinsRate_sub_low_occ hc, tendsto_ballsBinsRate_atTop_low_occ hc⟩

/-- Positivity threshold of the multinomial balls-and-bins rate: `0 < ballsBinsRate c δ` iff
`δ < 1 - exp(-c)`. -/
theorem ballsBinsRate_pos_iff_lt {c δ : ℝ} (hc : 0 < c) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ballsBinsRate c δ ↔ δ < 1 - Real.exp (-c) :=
  ballsBinsRate_pos_iff hc hδ

/-- Comparison between the Poisson and multinomial sampling models:
for fixed `c > 0`, the Poisson occupancy rate equals `D(1 - δ ‖ exp(-c))` for `δ ≤ 1 - exp(-c)`,
governs the exact Poisson large-deviations limit, never exceeds `ballsBinsRate c δ`, is strictly
smaller at some `δ ∈ (0, 1)`, and converges to the finite limit `c` as `δ → 0⁺`. -/
theorem poisson_vs_multinomial_comparison {c : ℝ} (hc : 0 < c) :
    (∀ δ : ℝ, δ ≤ 1 - Real.exp (-c) →
      poissonBallsBinsRate c δ = binaryKLDiv (1 - δ) (Real.exp (-c))) ∧
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ K : ℕ → ℕ,
      Tendsto (fun M : ℕ ↦ (K M : ℝ) / (M : ℝ)) atTop (𝓝 δ) →
      Tendsto (fun M : ℕ ↦ -(1 / (M : ℝ)) * Real.log (poissonBallsBinsLeProb (c * M) M (K M)))
        atTop (𝓝 (poissonBallsBinsRate c δ))) ∧
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1, poissonBallsBinsRate c δ ≤ ballsBinsRate c δ) ∧
    (∃ δ ∈ Set.Ioo (0 : ℝ) 1, poissonBallsBinsRate c δ < ballsBinsRate c δ) ∧
    Tendsto (poissonBallsBinsRate c) (𝓝[>] (0 : ℝ)) (𝓝 c) :=
  ⟨fun _ hle ↦ poissonBallsBinsRate_eq_one_sub hle,
    fun _ hδ _ hK ↦ tendsto_neg_div_log_poissonBallsBinsLeProb hc hδ hK,
    fun _ hδ ↦ poissonBallsBinsRate_le_ballsBinsRate hc hδ,
    exists_poissonBallsBinsRate_lt_ballsBinsRate hc,
    tendsto_poissonBallsBinsRate_low_occ hc⟩

end BallsAndBins

/-! ### 2. Genie Partial Frequency Vector, Markov Sufficiency, and Occupancy Domination -/

section GenieSufficiency

/-- Genie partial frequency vector `v` revealed upon observing sample sequence `y` from outer
codeword `A`: entry `x` equals `A.1.count x` if `x` was sampled at least once, and `0` otherwise.
-/
def partialFreqVec {Q M N : ℕ} (A : OuterCodeword Q M) (y : Fin N → Fin Q) : Fin Q → ℕ :=
  fun x ↦ if x ∈ Finset.univ.image y then A.1.count x else 0

theorem partialFreqVec_def {Q M N : ℕ} (A : OuterCodeword Q M) (y : Fin N → Fin Q) :
    partialFreqVec A y = fun x ↦ if x ∈ Finset.univ.image y then A.1.count x else 0 := by rfl

@[simp, grind =]
theorem partialFreqVec_apply {Q M N : ℕ} (A : OuterCodeword Q M) (y : Fin N → Fin Q) (x : Fin Q) :
    partialFreqVec A y x = if x ∈ Finset.univ.image y then A.1.count x else 0 := by rfl

/-- Support `supp(v) = {x : Fin Q | 0 < v x}` of a partial frequency vector `v`. -/
def partialFreqSupp {Q : ℕ} (v : Fin Q → ℕ) : Finset (Fin Q) :=
  Finset.univ.filter fun x ↦ 0 < v x

theorem partialFreqSupp_def {Q : ℕ} (v : Fin Q → ℕ) :
    partialFreqSupp v = Finset.univ.filter fun x ↦ 0 < v x := by rfl

@[simp, grind =]
theorem mem_partialFreqSupp_iff {Q : ℕ} (v : Fin Q → ℕ) (x : Fin Q) :
    x ∈ partialFreqSupp v ↔ 0 < v x := by simp [partialFreqSupp_def]

/-- The support of `partialFreqVec A y` is always a subset of `Finset.univ.image y`. -/
theorem partialFreqSupp_partialFreqVec_subset {Q M N : ℕ} (A : OuterCodeword Q M)
    (y : Fin N → Fin Q) :
    partialFreqSupp (partialFreqVec A y) ⊆ Finset.univ.image y := by
  intro x hx
  rw [mem_partialFreqSupp_iff, partialFreqVec_apply] at hx
  by_contra hmem
  simp [hmem] at hx

/-- When every sampled molecule `y r` belongs to `A.1`, `partialFreqSupp (partialFreqVec A y)`
equals `Finset.univ.image y`. -/
theorem partialFreqSupp_partialFreqVec_eq_image {Q M N : ℕ} (A : OuterCodeword Q M)
    {y : Fin N → Fin Q} (hy : ∀ r : Fin N, y r ∈ A.1) :
    partialFreqSupp (partialFreqVec A y) = Finset.univ.image y := by
  refine Finset.Subset.antisymm (partialFreqSupp_partialFreqVec_subset A y) fun x hx ↦ ?_
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
  rw [mem_partialFreqSupp_iff, partialFreqVec_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  exact Multiset.count_pos.mpr (hy r)

/-- The entries of `partialFreqVec A y` sum to at most `M`. -/
theorem sum_partialFreqVec_le {Q M N : ℕ} (A : OuterCodeword Q M) (y : Fin N → Fin Q) :
    ∑ x : Fin Q, partialFreqVec A y x ≤ M := by
  have hcard : ∑ x : Fin Q, A.1.count x = M := by
    refine (Finset.sum_subset (Finset.subset_univ A.1.toFinset) fun x _ hx ↦
      Multiset.count_eq_zero.mpr (by simpa using hx)).symm.trans ?_
    exact (Multiset.toFinset_sum_count_eq A.1).trans A.2
  refine (Finset.sum_le_sum fun x _ ↦ ?_).trans_eq hcard
  rw [partialFreqVec_apply]; split_ifs <;> omega

private noncomputable def genieSeqWeight {Q : ℕ} (N : ℕ) (v : Fin Q → ℕ)
    (y : Fin N → Fin Q) : ℝ≥0∞ :=
  if Finset.univ.image y = partialFreqSupp v then ∏ r : Fin N, (v (y r) : ℝ≥0∞) else 0

private lemma sum_genieSeqWeight_ne_top {Q : ℕ} (N : ℕ) (v : Fin Q → ℕ) :
    (∑ y : Fin N → Fin Q, genieSeqWeight N v y) ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun y _ ↦ by
    unfold genieSeqWeight
    split_ifs
    · exact ENNReal.prod_ne_top fun r _ ↦ ENNReal.natCast_ne_top (v (y r))
    · exact ENNReal.zero_ne_top

/-- Message-independent Markov simulation kernel reconstructing `y : Fin N → Fin Q` from `v`. -/
noncomputable def genieSimKernel {Q : ℕ} (hQ : 0 < Q) (N : ℕ) (v : Fin Q → ℕ) :
    PMF (Fin N → Fin Q) :=
  if hZ : (∑ y : Fin N → Fin Q, genieSeqWeight N v y) = 0 then
    PMF.pure (fun _ ↦ ⟨0, hQ⟩)
  else
    PMF.ofFintype
      (fun y ↦ genieSeqWeight N v y / ∑ y' : Fin N → Fin Q, genieSeqWeight N v y')
      (by
        simp_rw [ENNReal.div_eq_inv_mul]
        rw [← Finset.mul_sum, ENNReal.inv_mul_cancel hZ (sum_genieSeqWeight_ne_top N v)])

private lemma noiseless_outputLaw_eq_sampleLaw {Q M : ℕ} (N : ℕ) (hM : 0 < M)
    (A : OuterCodeword Q M) :
    outputLaw N A.1 A.2 hM (noiselessChannel Q) = sampleLaw N (singleSamplePMF A.1 A.2 hM) := by
  have hnc : noiselessChannel Q = PMF.pure := funext (noiselessChannel_apply Q)
  rw [outputLaw_def, hnc, PMF.bind_pure]

private lemma sum_fiberwise_image {α β M' : Type*} [DecidableEq β]
    [AddCommMonoid M'] (S : Finset α) (f : α → β) (g : α → M') :
    ∑ x ∈ S, g x = ∑ b ∈ S.image f, ∑ x ∈ S with f x = b, g x := by
  classical
  have hdisj : Set.PairwiseDisjoint (S.image f : Set β) (fun b ↦ S.filter fun x ↦ f x = b) :=
    fun _ _ _ _ hb ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hb (h1.symm.trans h2)
  have hunion : (S.image f).biUnion (fun b ↦ S.filter fun x ↦ f x = b) = S := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦ ⟨f x, ⟨x, hx, rfl⟩, hx, rfl⟩⟩
  rw [← Finset.sum_biUnion hdisj, hunion]

/-- Markov sufficiency of the genie partial frequency vector: mapping the noiseless output law to
`partialFreqVec A` and binding with `genieSimKernel hQ N` reproduces the noiseless output law. -/
theorem genieSimKernel_bind_eq_noiseless_outputLaw {Q M : ℕ} (hQ : 0 < Q) (hM : 0 < M) (N : ℕ)
    (A : OuterCodeword Q M) :
    ((outputLaw N A.1 A.2 hM (noiselessChannel Q)).map (partialFreqVec A)).bind
        (genieSimKernel hQ N) =
      outputLaw N A.1 A.2 hM (noiselessChannel Q) := by
  classical
  rw [noiseless_outputLaw_eq_sampleLaw, PMF.bind_map]
  set P := sampleLaw N (singleSamplePMF A.1 A.2 hM)
  ext y
  rw [PMF.bind_apply, tsum_fintype]
  simp_rw [Function.comp_apply]
  let S : Finset (Fin N → Fin Q) := Finset.univ.filter fun y' ↦ P y' ≠ 0
  have hP_formula : ∀ y' : Fin N → Fin Q,
      P y' = (M : ℝ≥0∞)⁻¹ ^ N * ∏ r : Fin N, (A.1.count (y' r) : ℝ≥0∞) := fun y' ↦ by
    simp only [P, sampleLaw_apply, singleSamplePMF_apply, ENNReal.div_eq_inv_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hmem_S : ∀ y' : Fin N → Fin Q, y' ∈ S ↔ ∀ r : Fin N, y' r ∈ A.1 := by
    intro y'
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hP_formula]
    have hMinv : (M : ℝ≥0∞)⁻¹ ^ N ≠ 0 :=
      pow_ne_zero N (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top M))
    rw [mul_ne_zero_iff, and_iff_right hMinv, Finset.prod_ne_zero_iff]
    simp [Multiset.count_eq_zero]
  have hS_char : ∀ {y₀ : Fin N → Fin Q} (hy₀ : y₀ ∈ S) (y'' : Fin N → Fin Q),
      (y'' ∈ S ∧ partialFreqVec A y'' = partialFreqVec A y₀) ↔
        Finset.univ.image y'' = partialFreqSupp (partialFreqVec A y₀) := by
    intro y₀ hy₀ y''
    have himg₀ := partialFreqSupp_partialFreqVec_eq_image A ((hmem_S y₀).mp hy₀)
    refine ⟨fun ⟨hy'', hveq⟩ ↦ hveq ▸
      (partialFreqSupp_partialFreqVec_eq_image A ((hmem_S y'').mp hy'')).symm, fun himg ↦ ?_⟩
    have himg_eq : Finset.univ.image y'' = Finset.univ.image y₀ := himg.trans himg₀
    refine ⟨(hmem_S y'').mpr fun r ↦ ?_, funext fun x ↦ by simp [partialFreqVec_apply, himg_eq]⟩
    obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp
      (himg_eq ▸ Finset.mem_image_of_mem y'' (Finset.mem_univ r))
    exact hr₀ ▸ (hmem_S y₀).mp hy₀ r₀
  have hweight_eq : ∀ {y₀ : Fin N → Fin Q} (hy₀ : y₀ ∈ S) (y'' : Fin N → Fin Q),
      (M : ℝ≥0∞)⁻¹ ^ N * genieSeqWeight N (partialFreqVec A y₀) y'' =
        if y'' ∈ S ∧ partialFreqVec A y'' = partialFreqVec A y₀ then P y'' else 0 := by
    intro y₀ hy₀ y''
    by_cases hcond : y'' ∈ S ∧ partialFreqVec A y'' = partialFreqVec A y₀
    · have himg := (hS_char hy₀ y'').mp hcond
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, genieSeqWeight,
        ite_eq_left_iff.mpr fun h ↦ absurd himg h, hP_formula]
      congr 1
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hx : y'' r ∈ Finset.univ.image y₀ := by
        rw [← partialFreqSupp_partialFreqVec_eq_image A ((hmem_S y₀).mp hy₀), ← himg]
        exact Finset.mem_image_of_mem y'' (Finset.mem_univ r)
      simp [partialFreqVec_apply, hx]
    · have hnimg : Finset.univ.image y'' ≠ partialFreqSupp (partialFreqVec A y₀) :=
        fun h ↦ hcond ((hS_char hy₀ y'').mpr h)
      simp [genieSeqWeight, hcond, hnimg]
  have hrestrict : ∑ y' : Fin N → Fin Q, P y' * genieSimKernel hQ N (partialFreqVec A y') y =
      ∑ y' ∈ S, P y' * genieSimKernel hQ N (partialFreqVec A y') y :=
    (Finset.sum_subset (Finset.subset_univ S) fun y' _ hy' ↦ by
      have h0 : P y' = 0 := by simpa [S] using hy'
      simp [h0]).symm
  rw [hrestrict, sum_fiberwise_image S (partialFreqVec A)]
  have hfiber : ∀ v ∈ S.image (partialFreqVec A),
      (∑ y' ∈ S with partialFreqVec A y' = v,
          P y' * genieSimKernel hQ N (partialFreqVec A y') y) =
        if y ∈ S ∧ partialFreqVec A y = v then P y else 0 := by
    intro v hv
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hv
    have hcongr : ∑ y' ∈ S with partialFreqVec A y' = partialFreqVec A y₀,
          P y' * genieSimKernel hQ N (partialFreqVec A y') y =
        (∑ y' ∈ S with partialFreqVec A y' = partialFreqVec A y₀, P y') *
          genieSimKernel hQ N (partialFreqVec A y₀) y := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun y' hy' ↦ by rw [(Finset.mem_filter.mp hy').2]
    have hsum_P : (∑ y' ∈ S with partialFreqVec A y' = partialFreqVec A y₀, P y') =
        (M : ℝ≥0∞)⁻¹ ^ N * ∑ y'' : Fin N → Fin Q, genieSeqWeight N (partialFreqVec A y₀) y'' := by
      rw [Finset.mul_sum]; simp_rw [hweight_eq hy₀]; rw [← Finset.sum_filter]
      congr 1; ext y''; simp
    have hZ_ne : (∑ y'' : Fin N → Fin Q, genieSeqWeight N (partialFreqVec A y₀) y'') ≠ 0 := by
      intro hZ0
      have hle : P y₀ ≤ ∑ y' ∈ S with partialFreqVec A y' = partialFreqVec A y₀, P y' :=
        Finset.single_le_sum (f := P) (fun _ _ ↦ bot_le) (Finset.mem_filter.mpr ⟨hy₀, rfl⟩)
      rw [hsum_P, hZ0, mul_zero, nonpos_iff_eq_zero] at hle
      exact (Finset.mem_filter.mp hy₀).2 hle
    have hker : genieSimKernel hQ N (partialFreqVec A y₀) y =
        genieSeqWeight N (partialFreqVec A y₀) y /
          ∑ y'', genieSeqWeight N (partialFreqVec A y₀) y'' := by
      unfold genieSimKernel
      split_ifs with hZ0
      · exact absurd hZ0 hZ_ne
      · rfl
    rw [hcongr, hsum_P, hker, mul_assoc, ENNReal.div_eq_inv_mul, ← mul_assoc (∑ y'', _),
      ENNReal.mul_inv_cancel hZ_ne (sum_genieSeqWeight_ne_top N (partialFreqVec A y₀)), one_mul,
      hweight_eq hy₀ y]
  rw [Finset.sum_congr rfl hfiber]
  by_cases hyS : y ∈ S
  · rw [Finset.sum_eq_single (partialFreqVec A y)]
    · simp [hyS]
    · intro v _ hv; simp [hv.symm]
    · intro hmem; exact absurd (Finset.mem_image_of_mem (partialFreqVec A) hyS) hmem
  · rw [Finset.sum_eq_zero fun v _ ↦ by simp [hyS]]
    have h0 : P y = 0 := by simpa [S] using hyS
    exact h0.symm

/-- Genie output law on `Fin Q → ℕ` induced by `partialFreqVec A` under the noiseless channel. -/
noncomputable def genieOutputLaw {Q M : ℕ} (N : ℕ) (hM : 0 < M) (A : OuterCodeword Q M) :
    PMF (Fin Q → ℕ) :=
  (outputLaw N A.1 A.2 hM (noiselessChannel Q)).map (partialFreqVec A)

theorem genieOutputLaw_def {Q M : ℕ} (N : ℕ) (hM : 0 < M) (A : OuterCodeword Q M) :
    genieOutputLaw N hM A =
      (outputLaw N A.1 A.2 hM (noiselessChannel Q)).map (partialFreqVec A) := by rfl

/-- Sufficiency + Yao's minimax reduction to deterministic genie decoders
`g : (Fin Q → ℕ) → Fin J`. -/
theorem exists_det_genie_le_avgErrProb {Q M J N : ℕ} (hQ : 0 < Q) (hM : 0 < M) (hJ : 0 < J)
    (C : OuterCodebook Q M J) (dec : (Fin N → Fin Q) → PMF (Fin J)) :
    ∃ g : (Fin Q → ℕ) → Fin J,
      (J : ℝ)⁻¹ * ∑ m : Fin J, (1 - ((genieOutputLaw N hM (C m)).map g m).toReal) ≤
        avgErrProb hM C (noiselessChannel Q) dec := by
  classical
  let g_rand : (Fin Q → ℕ) → PMF (Fin J) := fun v ↦ (genieSimKernel hQ N v).bind dec
  have hsuff : ∀ m : Fin J,
      (genieOutputLaw N hM (C m)).bind g_rand =
        (outputLaw N (C m).1 (C m).2 hM (noiselessChannel Q)).bind dec := fun m ↦ by
    rw [genieOutputLaw_def, ← PMF.bind_bind, genieSimKernel_bind_eq_noiseless_outputLaw hQ hM N]
  have hmax : ∀ v : Fin Q → ℕ, ∃ m₀ : Fin J, ∀ m : Fin J,
      (genieOutputLaw N hM (C m) v).toReal ≤ (genieOutputLaw N hM (C m₀) v).toReal := fun v ↦
    have : Nonempty (Fin J) := Fin.pos_iff_nonempty.mp hJ
    Finset.exists_max_image Finset.univ
      (fun m ↦ (genieOutputLaw N hM (C m) v).toReal) Finset.univ_nonempty |>.imp
        fun m₀ hm₀ m ↦ hm₀.2 m (Finset.mem_univ m)
  choose g hg using hmax
  refine ⟨g, ?_⟩
  rw [avgErrProb_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let V : Finset (Fin Q → ℕ) :=
    Finset.univ.biUnion fun m : Fin J ↦
      (Finset.univ : Finset (Fin N → Fin Q)).image (partialFreqVec (N := N) (C m))
  have hsupp : ∀ (m : Fin J) (v : Fin Q → ℕ), v ∉ V → genieOutputLaw N hM (C m) v = 0 := by
    intro m v hv
    rw [genieOutputLaw_def, PMF.map_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    split_ifs with hvy
    · exact absurd (Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m,
        hvy ▸ Finset.mem_image_of_mem (partialFreqVec (N := N) (C m)) (Finset.mem_univ y)⟩) hv
    · rfl
  have hbind_sum : ∀ (d' : (Fin Q → ℕ) → PMF (Fin J)),
      ∑ m : Fin J, (1 - (((genieOutputLaw N hM (C m)).bind d') m).toReal) =
        (J : ℝ) - ∑ v ∈ V, ∑ m : Fin J,
          (genieOutputLaw N hM (C m) v).toReal * (d' v m).toReal := by
    intro d'
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PMF.bind_apply, tsum_eq_sum fun v hv ↦ by simp [hsupp m v hv],
      ENNReal.toReal_sum fun v _ ↦
        ENNReal.mul_ne_top (PMF.apply_ne_top _ v) (PMF.apply_ne_top _ m)]
    exact Finset.sum_congr rfl fun v _ ↦ ENNReal.toReal_mul
  have hrhs : ∑ m : Fin J, condErrProb hM (C m) (noiselessChannel Q) dec m =
      ∑ m : Fin J, (1 - (((genieOutputLaw N hM (C m)).bind g_rand) m).toReal) :=
    Finset.sum_congr rfl fun m _ ↦ by rw [condErrProb_def, hsuff m]
  have hlhs : ∑ m : Fin J, (1 - ((genieOutputLaw N hM (C m)).map g m).toReal) =
      ∑ m : Fin J, (1 - (((genieOutputLaw N hM (C m)).bind (fun v ↦ PMF.pure (g v))) m).toReal) :=
    rfl
  rw [hlhs, hrhs, hbind_sum, hbind_sum]
  refine sub_le_sub_left (Finset.sum_le_sum fun v _ ↦ ?_) _
  calc
    ∑ m : Fin J, (genieOutputLaw N hM (C m) v).toReal * (g_rand v m).toReal
      ≤ ∑ m : Fin J, (genieOutputLaw N hM (C (g v)) v).toReal * (g_rand v m).toReal :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (hg v m) ENNReal.toReal_nonneg
    _ = (genieOutputLaw N hM (C (g v)) v).toReal * ∑ m : Fin J, (g_rand v m).toReal := by
        rw [Finset.mul_sum]
    _ = (genieOutputLaw N hM (C (g v)) v).toReal := by rw [sum_pmf_toReal_eq_one, mul_one]
    _ = ∑ m : Fin J, (genieOutputLaw N hM (C m) v).toReal * (PMF.pure (g v) m).toReal := by
        rw [Finset.sum_eq_single (g v)]
        · simp
        · intro m _ hm; simp [PMF.pure_apply, hm]
        · intro hmem; exact absurd (Finset.mem_univ (g v)) hmem

/-- Tagged-molecule occupancy domination (`p̂(m) ≥ p(N, M, K)`). -/
theorem ballsBinsLeProb_le_noiseless_supp_le {Q M : ℕ} (hM : 0 < M) (N K : ℕ)
    (A : OuterCodeword Q M) :
    ballsBinsLeProb N M K ≤
      ∑ y : Fin N → Fin Q with (partialFreqSupp (partialFreqVec A y)).card ≤ K,
        (outputLaw N A.1 A.2 hM (noiselessChannel Q) y).toReal := by
  classical
  obtain ⟨ℓ, hℓ⟩ := exists_listing A.1 A.2
  let Φ : (Fin N → Fin M) → (Fin N → Fin Q) := fun s r ↦ ℓ (s r)
  set U := sampleLaw N (uniformFinPMF hM)
  have hlaw : outputLaw N A.1 A.2 hM (noiselessChannel Q) = U.map Φ := by
    rw [noiseless_outputLaw_eq_sampleLaw, singleSamplePMF_eq_map_uniform A.1 A.2 hM hℓ,
      sampleLaw_map]
  rw [← sum_sampleLaw_uniform_occupiedBinCount_le hM N K, hlaw]
  have hterm : ∀ y : Fin N → Fin Q,
      ((U.map Φ) y).toReal = ∑ s : Fin N → Fin M with Φ s = y, (U s).toReal := fun y ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun s _ ↦ (by
      split_ifs
      · exact PMF.apply_ne_top U s
      · exact ENNReal.zero_ne_top), Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : Φ s = y
    · simp only [h, ↓reduceIte]
    · have hne : y ≠ Φ s := Ne.symm h
      simp only [h, hne, ↓reduceIte, ENNReal.toReal_zero]
  simp_rw [hterm]
  let SY := Finset.univ.filter fun y : Fin N → Fin Q ↦
    (partialFreqSupp (partialFreqVec A y)).card ≤ K
  have hdisj : Set.PairwiseDisjoint (SY : Set (Fin N → Fin Q))
      (fun y ↦ Finset.univ.filter fun s : Fin N → Fin M ↦ Φ s = y) :=
    fun _ _ _ _ hy ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hy (h1.symm.trans h2)
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ ENNReal.toReal_nonneg
  intro s hs
  refine Finset.mem_biUnion.mpr ⟨Φ s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have himg : Finset.univ.image (Φ s) = (Finset.univ.image s).image ℓ := by ext x; simp [Φ]
  calc
    (partialFreqSupp (partialFreqVec A (Φ s))).card
      ≤ (Finset.univ.image (Φ s)).card :=
        Finset.card_le_card (partialFreqSupp_partialFreqVec_subset A (Φ s))
    _ ≤ (Finset.univ.image s).card := himg ▸ Finset.card_image_le
    _ ≤ K := by rw [← occupiedBinCount_def]; exact (Finset.mem_filter.mp hs).2

end GenieSufficiency

/-! ### 3. Counting Valid Genie Vectors and Non-Asymptotic Converse Bounds -/

section ValidGenieCounting

/-- Finite set of all valid genie partial frequency vectors `v : Fin Q → ℕ` with support size at
most `K` and total multiplicity `∑ x, v x ≤ M`. -/
def validGenieVecFinset (Q M K : ℕ) : Finset (Fin Q → ℕ) :=
  let emb : (Fin Q → Fin (M + 1)) ↪ (Fin Q → ℕ) :=
    ⟨fun f x ↦ (f x).1, fun _ _ h ↦ funext fun x ↦ Fin.ext (congrFun h x)⟩
  (Finset.univ.map emb).filter fun v ↦ (partialFreqSupp v).card ≤ K ∧ ∑ x : Fin Q, v x ≤ M

@[simp, grind =]
theorem mem_validGenieVecFinset_iff {Q M K : ℕ} (v : Fin Q → ℕ) :
    v ∈ validGenieVecFinset Q M K ↔ (partialFreqSupp v).card ≤ K ∧ ∑ x : Fin Q, v x ≤ M := by
  simp only [validGenieVecFinset, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hK, hM⟩ ↦ ⟨⟨fun x ↦ ⟨v x, Nat.lt_succ_of_le ?_⟩, rfl⟩, hK, hM⟩⟩
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)).trans hM

private def genieCumSum {Q : ℕ} (v : Fin Q → ℕ) (x : Fin Q) : ℕ :=
  ∑ y : Fin Q with y ≤ x, v y

private lemma genieCumSum_pos_of_mem_supp {Q : ℕ} {v : Fin Q → ℕ} {x : Fin Q}
    (hx : x ∈ partialFreqSupp v) : 1 ≤ genieCumSum v x := by
  have hvx : 0 < v x := (mem_partialFreqSupp_iff v x).mp hx
  have hle : v x ≤ genieCumSum v x :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_rfl⟩)
  omega

private lemma genieCumSum_le_sum {Q : ℕ} (v : Fin Q → ℕ) (x : Fin Q) :
    genieCumSum v x ≤ ∑ y : Fin Q, v y :=
  Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

private lemma genieCumSum_strictMono_on_supp {Q : ℕ} {v : Fin Q → ℕ} {x₁ x₂ : Fin Q}
    (hx₂ : x₂ ∈ partialFreqSupp v) (hlt : x₁ < x₂) :
    genieCumSum v x₁ < genieCumSum v x₂ := by
  have hv₂ : 0 < v x₂ := (mem_partialFreqSupp_iff v x₂).mp hx₂
  have hsub : insert x₂ (Finset.univ.filter fun y : Fin Q ↦ y ≤ x₁) ⊆
      Finset.univ.filter fun y : Fin Q ↦ y ≤ x₂ := fun y hy ↦ by
    rcases Finset.mem_insert.mp hy with rfl | hy₁
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy₁).2.trans hlt.le⟩
  have hnotmem : x₂ ∉ Finset.univ.filter fun y : Fin Q ↦ y ≤ x₁ := by simp [not_le.mpr hlt]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := v) hsub fun _ _ _ ↦ Nat.zero_le _
  rw [Finset.sum_insert hnotmem] at hle
  unfold genieCumSum; omega

private lemma card_validGenieVec_supp_eq_le {Q M K : ℕ} (S : Finset (Fin Q)) :
    ({v ∈ validGenieVecFinset Q M K | partialFreqSupp v = S}).card ≤ 2 ^ M := by
  classical
  let F := {v ∈ validGenieVecFinset Q M K | partialFreqSupp v = S}
  let enc : {v // v ∈ F} → Finset (Fin M) := fun ⟨v, hv⟩ ↦
    have hvF := Finset.mem_filter.mp hv
    have hvM := (mem_validGenieVecFinset_iff v).mp hvF.1 |>.2
    S.attach.image fun ⟨x, hx⟩ ↦ ⟨genieCumSum v x - 1, by
      have := genieCumSum_pos_of_mem_supp (hvF.2 ▸ hx)
      have := (genieCumSum_le_sum v x).trans hvM
      omega⟩
  have hinj : Function.Injective enc := by
    rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
    by_contra hne
    have hvne : v₁ ≠ v₂ := fun h ↦ hne (Subtype.ext h)
    have hS₁ : partialFreqSupp v₁ = S := (Finset.mem_filter.mp hv₁).2
    have hS₂ : partialFreqSupp v₂ = S := (Finset.mem_filter.mp hv₂).2
    let D := Finset.univ.filter fun x : Fin Q ↦ v₁ x ≠ v₂ x
    have hDne : D.Nonempty := by
      by_contra hD0
      rw [Finset.not_nonempty_iff_eq_empty] at hD0
      exact hvne (funext fun x ↦ Classical.byContradiction fun hx ↦
        Finset.notMem_empty x (hD0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩))
    let x₀ := D.min' hDne
    have hx₀_ne : v₁ x₀ ≠ v₂ x₀ := (Finset.mem_filter.mp (Finset.min'_mem D hDne)).2
    have hx₀S : x₀ ∈ S := by
      by_contra hx₀nS
      have h0₁ : ¬ 0 < v₁ x₀ := by simpa [← hS₁] using hx₀nS
      have h0₂ : ¬ 0 < v₂ x₀ := by simpa [← hS₂] using hx₀nS
      omega
    have hlt_eq : ∀ y : Fin Q, y < x₀ → v₁ y = v₂ y := fun y hy ↦
      Classical.byContradiction fun hy_ne ↦
        not_le.mpr hy (Finset.min'_le D y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_ne⟩))
    have hcum_diff : genieCumSum v₁ x₀ + v₂ x₀ = genieCumSum v₂ x₀ + v₁ x₀ := by
      have hsplit : ∀ v : Fin Q → ℕ,
          genieCumSum v x₀ = (∑ y : Fin Q with y < x₀, v y) + v x₀ := fun v ↦ by
        unfold genieCumSum
        have hins : (Finset.univ.filter fun y : Fin Q ↦ y ≤ x₀) =
            insert x₀ (Finset.univ.filter fun y : Fin Q ↦ y < x₀) := by
          ext y; simp [le_iff_lt_or_eq, or_comm]
        rw [hins, Finset.sum_insert (by simp), add_comm]
      have hsum_eq : (∑ y : Fin Q with y < x₀, v₁ y) = ∑ y : Fin Q with y < x₀, v₂ y :=
        Finset.sum_congr rfl fun y hy ↦ hlt_eq y (Finset.mem_filter.mp hy).2
      rw [hsplit v₁, hsplit v₂, hsum_eq]; ring
    have hsep : ∀ (u w : Fin Q → ℕ) (huF : u ∈ F) (hwF : w ∈ F),
        (∀ y < x₀, u y = w y) → genieCumSum u x₀ < genieCumSum w x₀ →
        enc ⟨u, huF⟩ ≠ enc ⟨w, hwF⟩ := by
      intro u w huF hwF heq_lt hcum_lt h_enc_eq
      have huS : partialFreqSupp u = S := (Finset.mem_filter.mp huF).2
      have hwS : partialFreqSupp w = S := (Finset.mem_filter.mp hwF).2
      have huM := (mem_validGenieVecFinset_iff u).mp (Finset.mem_filter.mp huF).1 |>.2
      let p : Fin M := ⟨genieCumSum u x₀ - 1, by
        have := genieCumSum_pos_of_mem_supp (huS ▸ hx₀S)
        have := (genieCumSum_le_sum u x₀).trans huM
        omega⟩
      have hp_mem : p ∈ enc ⟨w, hwF⟩ :=
        h_enc_eq ▸ Finset.mem_image.mpr ⟨⟨x₀, hx₀S⟩, Finset.mem_attach _ _, rfl⟩
      obtain ⟨⟨z, hzS⟩, _, hz_eq⟩ := Finset.mem_image.mp hp_mem
      have hval_eq : genieCumSum w z - 1 = genieCumSum u x₀ - 1 := congrArg Fin.val hz_eq
      have := genieCumSum_pos_of_mem_supp (hwS ▸ hzS)
      have := genieCumSum_pos_of_mem_supp (huS ▸ hx₀S)
      rcases lt_trichotomy z x₀ with hzx | rfl | hxz
      · have hwu_z : genieCumSum w z = genieCumSum u z :=
          Finset.sum_congr rfl fun y hy ↦
            (heq_lt y (lt_of_le_of_lt (Finset.mem_filter.mp hy).2 hzx)).symm
        have := genieCumSum_strictMono_on_supp (huS ▸ hx₀S) hzx; omega
      · omega
      · have := genieCumSum_strictMono_on_supp (hwS ▸ hzS) hxz; omega
    rcases lt_or_gt_of_ne hx₀_ne with hv_lt | hv_gt
    · exact hsep v₁ v₂ hv₁ hv₂ hlt_eq (by omega) heq
    · exact hsep v₂ v₁ hv₂ hv₁ (fun y hy ↦ (hlt_eq y hy).symm) (by omega) heq.symm
  calc
    F.card = Fintype.card {v // v ∈ F} := (Fintype.card_coe F).symm
    _ ≤ Fintype.card (Finset (Fin M)) := Fintype.card_le_of_injective enc hinj
    _ = 2 ^ M := by rw [Fintype.card_finset, Fintype.card_fin]

/-- Combinatorial upper bound on the number of valid genie partial frequency vectors. -/
theorem card_validGenieVecFinset_le (Q M K : ℕ) :
    (validGenieVecFinset Q M K).card ≤ (∑ i ∈ Finset.range (K + 1), Q.choose i) * 2 ^ M := by
  classical
  let V := validGenieVecFinset Q M K
  let Supps : Finset (Finset (Fin Q)) :=
    (Finset.range (K + 1)).biUnion fun i ↦ (Finset.univ : Finset (Fin Q)).powersetCard i
  have himg_sub : V.image partialFreqSupp ⊆ Supps := fun S hS ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hS
    have hK := (mem_validGenieVecFinset_iff v).mp hv |>.1
    exact Finset.mem_biUnion.mpr ⟨(partialFreqSupp v).card, Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (K + 1) : Set ℕ)
      (fun i ↦ (Finset.univ : Finset (Fin Q)).powersetCard i) :=
    fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ hSi hSj ↦
      hij ((Finset.mem_powersetCard.mp hSi).2.symm.trans (Finset.mem_powersetCard.mp hSj).2)
  have hSupps_card : Supps.card = ∑ i ∈ Finset.range (K + 1), Q.choose i := by
    rw [Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  calc
    V.card = ∑ S ∈ V.image partialFreqSupp, ({v ∈ V | partialFreqSupp v = S}).card := by
        simp_rw [Finset.card_eq_sum_ones]; exact sum_fiberwise_image V partialFreqSupp fun _ ↦ 1
    _ ≤ ∑ _ ∈ V.image partialFreqSupp, 2 ^ M :=
        Finset.sum_le_sum fun S _ ↦ card_validGenieVec_supp_eq_le S
    _ ≤ ∑ _ ∈ Supps, 2 ^ M :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ Nat.zero_le _
    _ = (∑ i ∈ Finset.range (K + 1), Q.choose i) * 2 ^ M := by
        rw [Finset.sum_const, hSupps_card, smul_eq_mul]

/-- When `2 * K ≤ Q`, `∑ i ≤ K, Q.choose i ≤ (K + 1) * Q.choose K`. -/
theorem sum_choose_le_mul_choose_of_two_mul_le {Q K : ℕ} (hKQ : 2 * K ≤ Q) :
    ∑ i ∈ Finset.range (K + 1), Q.choose i ≤ (K + 1) * Q.choose K := by
  have hmono : ∀ i ≤ K, Q.choose i ≤ Q.choose K := by
    intro i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    clear hi
    induction d with
    | zero => simp
    | succ d ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  calc
    ∑ i ∈ Finset.range (K + 1), Q.choose i ≤ ∑ _ ∈ Finset.range (K + 1), Q.choose K :=
      Finset.sum_le_sum fun i hi ↦ hmono i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    _ = (K + 1) * Q.choose K := by simp

/-- Standard upper bound `Q.choose K ≤ (e * Q / K) ^ K` for `1 ≤ K`. -/
theorem choose_le_exp_one_mul_div_pow {Q K : ℕ} (hK : 1 ≤ K) :
    (Q.choose K : ℝ) ≤ (Real.exp 1 * (Q : ℝ) / (K : ℝ)) ^ K := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have h1 : (Q.choose K : ℝ) ≤ (Q : ℝ) ^ K / (K.factorial : ℝ) := Nat.choose_le_pow_div K Q
  have h2 : (K : ℝ) ^ K / (K.factorial : ℝ) ≤ (Real.exp 1) ^ K :=
    (Real.pow_div_factorial_le_exp (x := (K : ℝ)) hKpos.le K).trans_eq
      (by rw [← Real.exp_nat_mul, mul_one])
  calc
    (Q.choose K : ℝ) ≤ ((Q : ℝ) / (K : ℝ)) ^ K * ((K : ℝ) ^ K / (K.factorial : ℝ)) :=
        h1.trans_eq (by rw [div_pow]; field_simp [pow_ne_zero K hKpos.ne'])
    _ ≤ ((Q : ℝ) / (K : ℝ)) ^ K * (Real.exp 1) ^ K :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (by positivity) K)
    _ = (Real.exp 1 * (Q : ℝ) / (K : ℝ)) ^ K := by rw [← mul_pow]; congr 1; ring

/-- Non-asymptotic genie converse lower bound for any outer codebook and decoder on the noiseless
channel. -/
theorem genie_converse_avgErrProb_noiseless {Q M J : ℕ} (hQ : 0 < Q) (hM : 0 < M) (hJ : 0 < J)
    (N K : ℕ) (C : OuterCodebook Q M J) (dec : (Fin N → Fin Q) → PMF (Fin J)) :
    (1 - ((∑ i ∈ Finset.range (K + 1), Q.choose i) * 2 ^ M : ℝ) / (J : ℝ)) *
        ballsBinsLeProb N M K ≤
      avgErrProb hM C (noiselessChannel Q) dec := by
  classical
  obtain ⟨g, hg⟩ := exists_det_genie_le_avgErrProb hQ hM hJ C dec
  let W : Finset (Fin J) := (validGenieVecFinset Q M K).image g
  have hW_card : W.card ≤ (∑ i ∈ Finset.range (K + 1), Q.choose i) * 2 ^ M :=
    Finset.card_image_le.trans (card_validGenieVecFinset_le Q M K)
  have hW_le_J : W.card ≤ J := (Finset.card_le_univ W).trans_eq (Fintype.card_fin J)
  have hmiss : ∀ m ∈ Finset.univ \ W,
      ballsBinsLeProb N M K ≤ 1 - ((genieOutputLaw N hM (C m)).map g m).toReal := by
    intro m hm
    have hmW : m ∉ W := (Finset.mem_sdiff.mp hm).2
    set P := outputLaw N (C m).1 (C m).2 hM (noiselessChannel Q)
    have hmap : (genieOutputLaw N hM (C m)).map g = P.map (g ∘ partialFreqVec (C m)) := by
      rw [genieOutputLaw_def, PMF.map_comp]
    have h1 : 1 - ((genieOutputLaw N hM (C m)).map g m).toReal =
        ∑ y : Fin N → Fin Q with g (partialFreqVec (C m) y) ≠ m, (P y).toReal := by
      rw [hmap, ← sum_pmf_toReal_eq_one P, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun y _ ↦ (by
          split_ifs
          · exact PMF.apply_ne_top P y
          · exact ENNReal.zero_ne_top),
        ← Finset.sum_sub_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [Function.comp_apply]
      by_cases hy : g (partialFreqVec (C m) y) = m
      · simp only [hy, ne_eq, not_true_eq_false, ↓reduceIte, sub_self]
      · have hne : m ≠ g (partialFreqVec (C m) y) := Ne.symm hy
        simp only [hy, hne, ne_eq, not_false_eq_true, ↓reduceIte, ENNReal.toReal_zero, sub_zero]
    rw [h1]
    refine (ballsBinsLeProb_le_noiseless_supp_le hM N K (C m)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ ENNReal.toReal_nonneg)
    intro y hy
    have hyK := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, fun hgm ↦ hmW ?_⟩
    exact hgm ▸ Finset.mem_image_of_mem g
      ((mem_validGenieVecFinset_iff _).mpr ⟨hyK, sum_partialFreqVec_le (C m) y⟩)
  have hsum_ge : (((Finset.univ \ W).card : ℝ) * ballsBinsLeProb N M K) ≤
      ∑ m : Fin J, (1 - ((genieOutputLaw N hM (C m)).map g m).toReal) := by
    calc
      ((Finset.univ \ W).card : ℝ) * ballsBinsLeProb N M K
        = ∑ _ ∈ Finset.univ \ W, ballsBinsLeProb N M K := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.univ \ W, (1 - ((genieOutputLaw N hM (C m)).map g m).toReal) :=
            Finset.sum_le_sum hmiss
      _ ≤ ∑ m : Fin J, (1 - ((genieOutputLaw N hM (C m)).map g m).toReal) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ ↦ by
              have hle : (((genieOutputLaw N hM (C m)).map g) m).toReal ≤ 1 :=
                ENNReal.toReal_le_of_le_ofReal zero_le_one
                  (by simpa only [ENNReal.ofReal_one] using
                    PMF.coe_le_one ((genieOutputLaw N hM (C m)).map g) m)
              linarith
  have hsdiff_card : ((Finset.univ \ W).card : ℝ) = (J : ℝ) - (W.card : ℝ) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hW_le_J]
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hcoeff : 1 - ((∑ i ∈ Finset.range (K + 1), Q.choose i) * 2 ^ M : ℝ) / (J : ℝ) ≤
      ((Finset.univ \ W).card : ℝ) / (J : ℝ) := by
    have hWR : (W.card : ℝ) ≤ ((∑ i ∈ Finset.range (K + 1), Q.choose i) * 2 ^ M : ℝ) := by
      exact_mod_cast hW_card
    rw [hsdiff_card, sub_div, div_self hJpos.ne']
    exact sub_le_sub_left (div_le_div_of_nonneg_right hWR hJpos.le) 1
  calc
    (1 - ((∑ i ∈ Finset.range (K + 1), Q.choose i) * 2 ^ M : ℝ) / (J : ℝ)) *
        ballsBinsLeProb N M K
      ≤ (((Finset.univ \ W).card : ℝ) / (J : ℝ)) * ballsBinsLeProb N M K :=
        mul_le_mul_of_nonneg_right hcoeff (ballsBinsLeProb_nonneg N M K)
    _ = (J : ℝ)⁻¹ * (((Finset.univ \ W).card : ℝ) * ballsBinsLeProb N M K) := by ring
    _ ≤ (J : ℝ)⁻¹ * ∑ m : Fin J, (1 - ((genieOutputLaw N hM (C m)).map g m).toReal) :=
        mul_le_mul_of_nonneg_left hsum_ge (by positivity)
    _ ≤ avgErrProb hM C (noiselessChannel Q) dec := hg

/-- Non-asymptotic genie converse lower bound for `optErrProb Q M J N hM T` on any discrete
sequencing channel `T : Fin Q → PMF β` (in particular `T = noiselessChannel Q`). -/
theorem genie_converse_optErrProb {β : Type*} [Fintype β] {Q M J : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hJ : 0 < J) (N K : ℕ) (T : Fin Q → PMF β) :
    (1 - ((∑ i ∈ Finset.range (K + 1), Q.choose i) * 2 ^ M : ℝ) / (J : ℝ)) *
        ballsBinsLeProb N M K ≤
      optErrProb Q M J N hM T := by
  have hnoiseless :
      (1 - ((∑ i ∈ Finset.range (K + 1), Q.choose i) * 2 ^ M : ℝ) / (J : ℝ)) *
          ballsBinsLeProb N M K ≤
        optErrProb Q M J N hM (noiselessChannel Q) :=
    (le_optErrProb_iff hQ hM hJ (noiselessChannel Q)).mpr
      (genie_converse_avgErrProb_noiseless hQ hM hJ N K)
  have hT : (fun x : Fin Q ↦ (noiselessChannel Q x).bind T) = T :=
    funext fun x ↦ by rw [noiselessChannel_apply, PMF.pure_bind]
  have hmono := optErrProb_mono_postprocess (N := N) hQ hM hJ (noiselessChannel Q) T
  rw [hT] at hmono
  exact hnoiseless.trans hmono

/-- Non-asymptotic genie converse lower bound for any separate inner/outer concatenated coding
protocol `(IC, C, dec)` on sequencing channel `W`. -/
theorem genie_converse_avgErrProb_concat {𝒳 𝒴 : Type*} {L Q M J : ℕ}
    (hQ : 0 < Q) (hM : 0 < M) (hJ : 0 < J) (N K : ℕ)
    (W : (Fin L → 𝒳) → PMF 𝒴) (IC : InnerCode 𝒳 L 𝒴 Q) (C : OuterCodebook Q M J)
    (dec : (Fin N → Fin Q) → PMF (Fin J)) :
    (1 - ((∑ i ∈ Finset.range (K + 1), Q.choose i) * 2 ^ M : ℝ) / (J : ℝ)) *
        ballsBinsLeProb N M K ≤
      avgErrProb hM C (innerTransition W IC) dec :=
  (genie_converse_optErrProb hQ hM hJ N K (innerTransition W IC)).trans
    (optErrProb_le_avgErrProb hM (innerTransition W IC) C dec)

end ValidGenieCounting

/-! ### 4. Asymptotic Genie Ratio Decay and Constant-Rate Converse -/

section AsymptoticConverse

private lemma eventually_pos_of_log_scaling {α R₀ : ℝ} {Q J : ℕ → ℕ}
    (hα : 1 < α) (hR₀ : 0 < R₀)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M : ℝ) / Real.log (M : ℝ)) atTop (𝓝 α))
    (hJ : Tendsto (fun M : ℕ ↦ Real.log (J M : ℝ) / ((M : ℝ) * Real.log (M : ℝ)))
      atTop (𝓝 ((α - 1) * R₀))) :
    ∀ᶠ M : ℕ in atTop, 0 < Q M ∧ 0 < J M := by
  filter_upwards [hQ.eventually (Ioi_mem_nhds (zero_lt_one.trans hα)),
    hJ.eventually (Ioi_mem_nhds (mul_pos (sub_pos.mpr hα) hR₀)),
    eventually_le_mul_log_natCast (a := 1) one_pos, eventually_ge_atTop (1 : ℕ)]
    with M hQM hJM hlogM hM1
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hlogMp : 0 < Real.log (M : ℝ) := by linarith
  have hlogQp := (lt_div_iff₀ hlogMp).mp hQM
  have hlogJp := (lt_div_iff₀ (mul_pos hMp hlogMp)).mp hJM
  rw [zero_mul] at hlogQp hlogJp
  refine ⟨?_, ?_⟩ <;> (by_contra h0; push Not at h0; have := Nat.le_zero.mp h0; simp_all)

/-- Asymptotic vanishing of the fraction `|W| / J` of messages covered by genie vectors of support
at most `⌊δ M⌋₊` whenever `1 < α`, `0 < δ < R₀`, `log Q / log M → α`, and
`log J / (M log M) → (α - 1) R₀`. -/
theorem tendsto_genie_valid_ratio_zero {α R₀ δ : ℝ} {Q J : ℕ → ℕ}
    (hα : 1 < α) (hδ0 : 0 < δ) (hδR : δ < R₀)
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M : ℝ) / Real.log (M : ℝ)) atTop (𝓝 α))
    (hJ : Tendsto (fun M : ℕ ↦ Real.log (J M : ℝ) / ((M : ℝ) * Real.log (M : ℝ)))
      atTop (𝓝 ((α - 1) * R₀))) :
    Tendsto
      (fun M : ℕ ↦
        ((∑ i ∈ Finset.range (⌊δ * (M : ℝ)⌋₊ + 1), (Q M).choose i) * 2 ^ M : ℝ) / (J M : ℝ))
      atTop (𝓝 0) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  set gap : ℝ := (α - 1) * (R₀ - δ)
  have hgap : 0 < gap := mul_pos hα1 (sub_pos.mpr hδR)
  set ε₁ : ℝ := min ((α - 1) / 2) (gap / (4 * δ))
  have hε₁ : 0 < ε₁ := lt_min (half_pos hα1) (by positivity)
  have hexp_decay : Tendsto (fun M : ℕ ↦ Real.exp (-(gap / 4) * (M : ℝ))) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < gap / 4)))).congr
        fun M ↦ by simp [Function.comp_apply, neg_mul]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_ hexp_decay
  set C_lin : ℝ := δ + δ * |1 - Real.log (δ / 2)| + Real.log 2 + 1
  filter_upwards [eventually_pos_of_log_scaling hα (hδ0.trans hδR) hQ hJ,
    hQ.eventually (Ioi_mem_nhds (sub_lt_self α hε₁)),
    hQ.eventually (Iio_mem_nhds (lt_add_of_pos_right α hε₁)),
    hJ.eventually (Ioi_mem_nhds (sub_lt_self ((α - 1) * R₀) (by positivity : 0 < gap / 4))),
    eventually_le_mul_log_natCast (a := 1) one_pos,
    eventually_le_mul_log_natCast (a := Real.log (2 * δ + 1)) (half_pos hα1),
    eventually_le_mul_log_natCast (a := 4 * C_lin) hgap,
    eventually_le_mul_natCast (a := 2) hδ0, eventually_ge_atTop (1 : ℕ)]
    with M ⟨hQ_pos, hJ_pos⟩ hQl hQh hJl hlogM1 hlogM_2δ hlogM_C hM2δ hM1
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith
  have hQ_posR : (0 : ℝ) < Q M := Nat.cast_pos.mpr hQ_pos
  have hJ_posR : (0 : ℝ) < J M := Nat.cast_pos.mpr hJ_pos
  have hlogQ_gt : (α - ε₁) * Real.log (M : ℝ) < Real.log (Q M : ℝ) :=
    (lt_div_iff₀ hlogM_pos).mp hQl
  have hlogQ_lt : Real.log (Q M : ℝ) < (α + ε₁) * Real.log (M : ℝ) :=
    (div_lt_iff₀ hlogM_pos).mp hQh
  have hlogJ_gt : ((α - 1) * R₀ - gap / 4) * ((M : ℝ) * Real.log (M : ℝ)) < Real.log (J M : ℝ) :=
    (lt_div_iff₀ (mul_pos hMpos hlogM_pos)).mp hJl
  set K_M : ℕ := ⌊δ * (M : ℝ)⌋₊
  have hKM_ge_half : δ * (M : ℝ) / 2 ≤ (K_M : ℝ) := by
    linarith [Nat.lt_floor_add_one (δ * (M : ℝ))]
  have hKM_1 : 1 ≤ K_M := by
    have : (1 : ℝ) ≤ (K_M : ℝ) := by linarith
    exact_mod_cast this
  have hKM_pos : (0 : ℝ) < K_M := Nat.cast_pos.mpr hKM_1
  have hKM_le : (K_M : ℝ) ≤ δ * (M : ℝ) := Nat.floor_le (by positivity)
  have h2KM_le_Q : 2 * K_M ≤ Q M := by
    have h1 : (1 + (α - 1) / 2) * Real.log (M : ℝ) ≤ Real.log (Q M : ℝ) :=
      (mul_le_mul_of_nonneg_right (by linarith [min_le_left ((α - 1) / 2) (gap / (4 * δ))])
        hlogM_pos.le).trans hlogQ_gt.le
    have h2 : Real.log ((2 * δ + 1) * (M : ℝ)) ≤ Real.log (Q M : ℝ) := by
      rw [Real.log_mul (by positivity) hMpos.ne']; linarith
    have h3 : (2 * δ + 1) * (M : ℝ) ≤ (Q M : ℝ) :=
      (Real.log_le_log_iff (by positivity) hQ_posR).mp h2
    have h4 : (2 * K_M : ℝ) ≤ (Q M : ℝ) := by
      have : ((2 * K_M : ℕ) : ℝ) = 2 * (K_M : ℝ) := by push_cast; rfl
      linarith [hKM_le, h3, hMpos]
    exact_mod_cast h4
  have hnum_le :
      ((∑ i ∈ Finset.range (K_M + 1), (Q M).choose i) * 2 ^ M : ℝ) ≤
        ((K_M : ℝ) + 1) * (Real.exp 1 * (Q M : ℝ) / (K_M : ℝ)) ^ K_M * (2 : ℝ) ^ M := by
    have hc1 : ((∑ i ∈ Finset.range (K_M + 1), (Q M).choose i) : ℝ) ≤
        ((K_M : ℝ) + 1) * ((Q M).choose K_M : ℝ) := by
      exact_mod_cast sum_choose_le_mul_choose_of_two_mul_le h2KM_le_Q
    calc
      ((∑ i ∈ Finset.range (K_M + 1), (Q M).choose i) * 2 ^ M : ℝ)
        ≤ (((K_M : ℝ) + 1) * ((Q M).choose K_M : ℝ)) * (2 : ℝ) ^ M := by
          push_cast; exact mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ ≤ ((K_M : ℝ) + 1) * (Real.exp 1 * (Q M : ℝ) / (K_M : ℝ)) ^ K_M * (2 : ℝ) ^ M :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (choose_le_exp_one_mul_div_pow hKM_1) (by positivity))
            (by positivity)
  set U : ℝ := ((K_M : ℝ) + 1) * (Real.exp 1 * (Q M : ℝ) / (K_M : ℝ)) ^ K_M * (2 : ℝ) ^ M /
    (J M : ℝ)
  have hU_pos : 0 < U := by positivity
  have hlog_KM_ge : Real.log (M : ℝ) + Real.log (δ / 2) ≤ Real.log (K_M : ℝ) := by
    have := Real.log_le_log (by positivity) hKM_ge_half
    rwa [show δ * (M : ℝ) / 2 = (M : ℝ) * (δ / 2) by ring,
      Real.log_mul hMpos.ne' (by positivity)] at this
  have hlog_base_le :
      Real.log (Real.exp 1 * (Q M : ℝ) / (K_M : ℝ)) ≤
        (α - 1 + ε₁) * Real.log (M : ℝ) + |1 - Real.log (δ / 2)| := by
    rw [Real.log_div (mul_pos (Real.exp_pos 1) hQ_posR).ne' hKM_pos.ne',
      Real.log_mul (Real.exp_pos 1).ne' hQ_posR.ne', Real.log_exp]
    linarith [le_abs_self (1 - Real.log (δ / 2))]
  have hlog_pow_le :
      (K_M : ℝ) * Real.log (Real.exp 1 * (Q M : ℝ) / (K_M : ℝ)) ≤
        (δ * (α - 1) + gap / 4) * ((M : ℝ) * Real.log (M : ℝ)) +
          δ * |1 - Real.log (δ / 2)| * (M : ℝ) := by
    have h1 : (K_M : ℝ) * Real.log (Real.exp 1 * (Q M : ℝ) / (K_M : ℝ)) ≤
        (δ * (M : ℝ)) * ((α - 1 + ε₁) * Real.log (M : ℝ) + |1 - Real.log (δ / 2)|) :=
      (mul_le_mul_of_nonneg_left hlog_base_le hKM_pos.le).trans
        (mul_le_mul_of_nonneg_right hKM_le (by positivity))
    have hδε : δ * ε₁ ≤ gap / 4 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hδ0.le).trans_eq (by field_simp [hδ0.ne'])
    have h2 : (δ * (α - 1) + δ * ε₁) * ((M : ℝ) * Real.log (M : ℝ)) ≤
        (δ * (α - 1) + gap / 4) * ((M : ℝ) * Real.log (M : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [h1, h2, show (δ * (M : ℝ)) *
        ((α - 1 + ε₁) * Real.log (M : ℝ) + |1 - Real.log (δ / 2)|) =
      (δ * (α - 1) + δ * ε₁) * ((M : ℝ) * Real.log (M : ℝ)) +
        δ * |1 - Real.log (δ / 2)| * (M : ℝ) by ring]
  have hlog_KM1_le : Real.log ((K_M : ℝ) + 1) ≤ (δ + 1) * (M : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (K_M : ℝ) + 1)]
  have hlogU : Real.log U ≤ -(gap / 4) * (M : ℝ) := by
    have hlogU_eq : Real.log U =
        Real.log ((K_M : ℝ) + 1) + (K_M : ℝ) * Real.log (Real.exp 1 * (Q M : ℝ) / (K_M : ℝ)) +
          (M : ℝ) * Real.log 2 - Real.log (J M : ℝ) := by
      dsimp only [U]
      rw [Real.log_div (by positivity) hJ_posR.ne', Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hgap_id : (δ * (α - 1) + gap / 4) - ((α - 1) * R₀ - gap / 4) = -(gap / 2) := by
      dsimp only [gap]; ring
    have hClin_le : C_lin * (M : ℝ) ≤ (gap / 4) * ((M : ℝ) * Real.log (M : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right hlogM_C hMpos.le
      linarith [show gap * Real.log (M : ℝ) * (M : ℝ) =
        4 * ((gap / 4) * ((M : ℝ) * Real.log (M : ℝ))) by ring]
    have hMlogM_ge : (gap / 4) * (M : ℝ) ≤ (gap / 4) * ((M : ℝ) * Real.log (M : ℝ)) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (by linarith [hlogM1])
    rw [hlogU_eq]
    dsimp only [C_lin] at hClin_le
    linarith [hlog_KM1_le, hlog_pow_le, hlogJ_gt, hClin_le, hMlogM_ge,
      show (δ * (α - 1) + gap / 4) * ((M : ℝ) * Real.log (M : ℝ)) -
          ((α - 1) * R₀ - gap / 4) * ((M : ℝ) * Real.log (M : ℝ)) =
        -(gap / 2) * ((M : ℝ) * Real.log (M : ℝ)) by rw [← sub_mul, hgap_id]]
  calc
    ((∑ i ∈ Finset.range (K_M + 1), (Q M).choose i) * 2 ^ M : ℝ) / (J M : ℝ)
      ≤ U := div_le_div_of_nonneg_right hnum_le hJ_posR.le
    _ = Real.exp (Real.log U) := (Real.exp_log hU_pos).symm
    _ ≤ Real.exp (-(gap / 4) * (M : ℝ)) := Real.exp_le_exp.mpr hlogU

private lemma tendsto_natFloor_mul_div_self {δ : ℝ} (hδ : 0 ≤ δ) :
    Tendsto (fun M : ℕ ↦ (⌊δ * (M : ℝ)⌋₊ : ℝ) / (M : ℝ)) atTop (𝓝 δ) := by
  have hinv : Tendsto (fun M : ℕ ↦ δ - 1 / (M : ℝ)) atTop (𝓝 δ) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM1
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    rw [show δ - 1 / (M : ℝ) = (δ * (M : ℝ) - 1) / (M : ℝ) by field_simp [hMpos.ne']]
    exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (δ * (M : ℝ))]) hMpos.le
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM1
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    exact (div_le_iff₀ hMpos).mpr (by linarith [Nat.floor_le (mul_nonneg hδ hMpos.le)])

/-- Constant-rate asymptotic genie converse for any family of discrete sequencing channels
`T M : Fin (Q M) → PMF (β M)` (in particular `noiselessChannel (Q M)`):
for `0 < c`, `1 < α`, `R₀ ∈ (0, 1)`, and integer scaling sequences `N Q J : ℕ → ℕ` with
`N M / M → c`, `log (Q M) / log M → α`, and `log (J M) / (M log M) → (α - 1) R₀`,
`optErrProb` is eventually strictly positive and its normalized negative log-probability is
eventually at most `ballsBinsRate c R₀ + ε` for every `ε > 0`. -/
theorem constant_rate_converse_optErrProb {β : ℕ → Type*} [∀ M, Fintype (β M)]
    {c α R₀ : ℝ} {N Q J : ℕ → ℕ}
    (hc : 0 < c) (hα : 1 < α) (hR₀ : R₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hN : Tendsto (fun M : ℕ ↦ (N M : ℝ) / (M : ℝ)) atTop (𝓝 c))
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M : ℝ) / Real.log (M : ℝ)) atTop (𝓝 α))
    (hJ : Tendsto (fun M : ℕ ↦ Real.log (J M : ℝ) / ((M : ℝ) * Real.log (M : ℝ)))
      atTop (𝓝 ((α - 1) * R₀)))
    (T : ∀ M, Fin (Q M) → PMF (β M)) :
    (∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M, 0 < optErrProb (Q M) M (J M) (N M) hM (T M)) ∧
    (∀ ε > 0, ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      -(1 / (M : ℝ)) * Real.log (optErrProb (Q M) M (J M) (N M) hM (T M)) ≤
        ballsBinsRate c R₀ + ε) := by
  have hpos_Q_J := eventually_pos_of_log_scaling hα hR₀.1 hQ hJ
  have hpart1 : ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      0 < optErrProb (Q M) M (J M) (N M) hM (T M) := by
    set δ₀ : ℝ := R₀ / 2
    have hδ₀_pos : 0 < δ₀ := half_pos hR₀.1
    have hrat0 := tendsto_genie_valid_ratio_zero hα hδ₀_pos (half_lt_self hR₀.1) hQ hJ
    filter_upwards [hpos_Q_J, hrat0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_le_mul_natCast (a := 1) hδ₀_pos] with M ⟨hQM, hJM⟩ hratM h1δ hM
    have hK1 : 1 ≤ ⌊δ₀ * (M : ℝ)⌋₊ := Nat.le_floor (by exact_mod_cast h1δ)
    have hp_pos := ballsBinsLeProb_pos_of_one_le (N := N M) hM hK1
    have hlb := genie_converse_optErrProb hQM hM hJM (N M) ⌊δ₀ * (M : ℝ)⌋₊ (T M)
    have hhalf : (1 / 2 : ℝ) * ballsBinsLeProb (N M) M ⌊δ₀ * (M : ℝ)⌋₊ ≤
        optErrProb (Q M) M (J M) (N M) hM (T M) :=
      (mul_le_mul_of_nonneg_right (by
        linarith [show ((∑ i ∈ Finset.range (⌊δ₀ * (M : ℝ)⌋₊ + 1), (Q M).choose i) * 2 ^ M : ℝ) /
          (J M : ℝ) < 1 / 2 from hratM]) hp_pos.le).trans hlb
    exact lt_of_lt_of_le (by positivity) hhalf
  refine ⟨hpart1, fun ε hε ↦ ?_⟩
  have hcont : ContinuousAt (ballsBinsRate c) R₀ :=
    (continuousOn_ballsBinsRate_right hc).continuousAt (Ioo_mem_nhds hR₀.1 hR₀.2)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually (Metric.ball_mem_nhds (ballsBinsRate c R₀) (half_pos hε)))
  set δ : ℝ := R₀ - min (R₀ / 2) (η / 2)
  have hmin_pos : 0 < min (R₀ / 2) (η / 2) := lt_min (half_pos hR₀.1) (half_pos hη)
  have hδ0 : 0 < δ := by
    linarith [min_le_left (R₀ / 2) (η / 2), show δ = R₀ - min (R₀ / 2) (η / 2) from rfl]
  have hδR : δ < R₀ := sub_lt_self R₀ hmin_pos
  have hfδ : ballsBinsRate c δ < ballsBinsRate c R₀ + ε / 2 := by
    have hdist : dist δ R₀ < η := by
      rw [Real.dist_eq, show δ - R₀ = -(min (R₀ / 2) (η / 2)) by dsimp only [δ]; ring,
        abs_neg, abs_of_pos hmin_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη)
    have h := hball hdist
    rw [Real.dist_eq, abs_sub_lt_iff] at h; linarith
  have hp_lim := tendsto_neg_div_log_ballsBinsLeProb hc ⟨hδ0, hδR.trans hR₀.2⟩ hN
    (tendsto_natFloor_mul_div_self hδ0.le)
  have hrat_lim := tendsto_genie_valid_ratio_zero hα hδ0 hδR hQ hJ
  have hlog2_lim : Tendsto (fun M : ℕ ↦ Real.log 2 / (M : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := Real.log 2)).div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hpos_Q_J,
    hrat_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hp_lim.eventually (Iio_mem_nhds hfδ),
    hlog2_lim.eventually (Iio_mem_nhds (half_pos hε)),
    eventually_le_mul_natCast (a := 1) hδ0] with M ⟨hQM, hJM⟩ hratM hpM hlog2M h1δ hM
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hK1 : 1 ≤ ⌊δ * (M : ℝ)⌋₊ := Nat.le_floor (by exact_mod_cast h1δ)
  have hp_pos := ballsBinsLeProb_pos_of_one_le (N := N M) hM hK1
  have hlb := genie_converse_optErrProb hQM hM hJM (N M) ⌊δ * (M : ℝ)⌋₊ (T M)
  have hhalf : (1 / 2 : ℝ) * ballsBinsLeProb (N M) M ⌊δ * (M : ℝ)⌋₊ ≤
      optErrProb (Q M) M (J M) (N M) hM (T M) :=
    (mul_le_mul_of_nonneg_right (by
      linarith [show ((∑ i ∈ Finset.range (⌊δ * (M : ℝ)⌋₊ + 1), (Q M).choose i) * 2 ^ M : ℝ) /
        (J M : ℝ) < 1 / 2 from hratM]) hp_pos.le).trans hlb
  have hlog_ge := Real.log_le_log (by positivity) hhalf
  rw [Real.log_mul (by norm_num) hp_pos.ne', show Real.log (1 / 2 : ℝ) = -Real.log 2 by
    rw [one_div, Real.log_inv]] at hlog_ge
  have hmul := mul_le_mul_of_nonpos_left hlog_ge
    (by linarith [div_pos one_pos hMpos] : -(1 / (M : ℝ)) ≤ 0)
  linarith [show -(1 / (M : ℝ)) *
      (-Real.log 2 + Real.log (ballsBinsLeProb (N M) M ⌊δ * (M : ℝ)⌋₊)) =
    Real.log 2 / (M : ℝ) +
      (-(1 / (M : ℝ)) * Real.log (ballsBinsLeProb (N M) M ⌊δ * (M : ℝ)⌋₊)) by ring]

/-- Constant-rate asymptotic genie converse uniformly over all separate inner/outer concatenated
coding protocols `(IC, C, dec)` on sequencing channels `W (L M)`. -/
theorem constant_rate_converse_concat_uniform {𝒳 : Type*} {𝒴 : ℕ → Type*}
    {c α R₀ : ℝ} {L N Q J : ℕ → ℕ}
    (hc : 0 < c) (hα : 1 < α) (hR₀ : R₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hN : Tendsto (fun M : ℕ ↦ (N M : ℝ) / (M : ℝ)) atTop (𝓝 c))
    (hQ : Tendsto (fun M : ℕ ↦ Real.log (Q M : ℝ) / Real.log (M : ℝ)) atTop (𝓝 α))
    (hJ : Tendsto (fun M : ℕ ↦ Real.log (J M : ℝ) / ((M : ℝ) * Real.log (M : ℝ)))
      atTop (𝓝 ((α - 1) * R₀)))
    (W : ∀ l, (Fin l → 𝒳) → PMF (𝒴 l)) :
    (∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      ∃ b > 0, ∀ (IC : InnerCode 𝒳 (L M) (𝒴 (L M)) (Q M)) (C : OuterCodebook (Q M) M (J M))
        (dec : (Fin (N M) → Fin (Q M)) → PMF (Fin (J M))),
        b ≤ avgErrProb hM C (innerTransition (W (L M)) IC) dec) ∧
    (∀ ε > 0, ∀ᶠ M : ℕ in atTop, ∀ hM : 0 < M,
      ∀ (IC : InnerCode 𝒳 (L M) (𝒴 (L M)) (Q M)) (C : OuterCodebook (Q M) M (J M))
        (dec : (Fin (N M) → Fin (Q M)) → PMF (Fin (J M))),
        0 < avgErrProb hM C (innerTransition (W (L M)) IC) dec ∧
        -(1 / (M : ℝ)) * Real.log (avgErrProb hM C (innerTransition (W (L M)) IC) dec) ≤
          ballsBinsRate c R₀ + ε) := by
  obtain ⟨hpos0, hrate0⟩ := constant_rate_converse_optErrProb hc hα hR₀ hN hQ hJ
    (fun M ↦ noiselessChannel (Q M))
  have hQJ := eventually_pos_of_log_scaling hα hR₀.1 hQ hJ
  have hle_noise : ∀ M (hQM : 0 < Q M) (hJM : 0 < J M) (hM : 0 < M)
      (IC : InnerCode 𝒳 (L M) (𝒴 (L M)) (Q M)) (C : OuterCodebook (Q M) M (J M))
      (dec : (Fin (N M) → Fin (Q M)) → PMF (Fin (J M))),
      optErrProb (Q M) M (J M) (N M) hM (noiselessChannel (Q M)) ≤
        avgErrProb hM C (innerTransition (W (L M)) IC) dec := by
    intro M hQM hJM hM IC C dec
    have hT : (fun x : Fin (Q M) ↦
        (noiselessChannel (Q M) x).bind (innerTransition (W (L M)) IC)) =
        innerTransition (W (L M)) IC :=
      funext fun x ↦ by rw [noiselessChannel_apply, PMF.pure_bind]
    have hmono := optErrProb_mono_postprocess (N := N M) hQM hM hJM
      (noiselessChannel (Q M)) (innerTransition (W (L M)) IC)
    rw [hT] at hmono
    exact hmono.trans (optErrProb_le_avgErrProb hM (innerTransition (W (L M)) IC) C dec)
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · filter_upwards [hpos0, hQJ] with M hp ⟨hQM, hJM⟩ hM
    exact ⟨optErrProb (Q M) M (J M) (N M) hM (noiselessChannel (Q M)), hp hM,
      fun IC C dec ↦ hle_noise M hQM hJM hM IC C dec⟩
  · filter_upwards [hpos0, hrate0 ε hε, hQJ] with M hp hr ⟨hQM, hJM⟩ hM IC C dec
    have hle := hle_noise M hQM hJM hM IC C dec
    have hpos_avg : 0 < avgErrProb hM C (innerTransition (W (L M)) IC) dec :=
      (hp hM).trans_le hle
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hlog := Real.log_le_log (hp hM) hle
    have hmul := mul_le_mul_of_nonpos_left hlog
      (by linarith [div_pos one_pos hMpos] : -(1 / (M : ℝ)) ≤ 0)
    exact ⟨hpos_avg, by linarith [hr hM]⟩

end AsymptoticConverse

end Papers.arxiv_2409_01223

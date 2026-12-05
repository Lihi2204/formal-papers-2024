module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianlong Zhang, Ercai Chen, Xiaoyao Zhou,
   "Multifractal level sets and metric mean dimension with potential", arXiv:2407.15027,
   https://arxiv.org/abs/2407.15027. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15027.PackingLevelSet

import PaperLib.Dynamics.HyperbolicMarkovCoding.DiscreteUpperBound
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Misiurewicz Level-Set Lower Bounds and Variational Comparison

This module formalizes under standard Lean axioms:
1. The scale-rescaled comparison between Romagnoli small-diameter open-cover entropy and
   small-diameter partition entropy (`romagnoliSmallDiamEntropy f μ (5 * ε) ≤
   Dynamics.smallDiamPartitionEntropy f μ ε`), yielding
   `hRomagnoliUpperMetricMeanDimPot f φ α ψ ≤ hUpperMetricMeanDimPot f φ α ψ` and
   `hRomagnoliLowerMetricMeanDimPot f φ α ψ ≤ hLowerMetricMeanDimPot f φ α ψ`.
2. Proposition 3.3 (`main.tex` lines 505–613, both upper and lower versions, and for both
   small-diameter partition entropy and Romagnoli small-diameter open-cover entropy), established
   via Gibbs-weighted empirical measures on `(n_k, ε)`-separated subsets of approximate Birkhoff
   level sets together with null-frontier small-diameter partition approximation.

## Main declarations

- `Papers.arxiv_2407_15027.romagnoliSmallDiamEntropy_five_mul_le_smallDiamPartitionEntropy`,
  `Papers.arxiv_2407_15027.hRomagnoliUpperMetricMeanDimPot_le_hUpperMetricMeanDimPot`,
  `Papers.arxiv_2407_15027.hRomagnoliLowerMetricMeanDimPot_le_hLowerMetricMeanDimPot`:
  Lebesgue-cover comparison between Romagnoli open-cover and partition variational functionals.
- `Papers.arxiv_2407_15027.exists_invMeasureLevelSet_ge_of_lt_gammaScale`:
  fixed-scale weighted Misiurewicz theorem constructing a single invariant probability measure in
  `invMeasureLevelSet f φ α` simultaneously witnessing the partition-entropy and Romagnoli
  open-cover-entropy lower bounds at scale `ε`.
- `Papers.arxiv_2407_15027.gammaScale_le_hScalePot`,
  `Papers.arxiv_2407_15027.gammaScale_le_hRomagnoliScalePot`,
  `Papers.arxiv_2407_15027.lambdaScale_le_hScalePot`,
  `Papers.arxiv_2407_15027.lambdaScale_le_hRomagnoliScalePot`:
  fixed-scale level-set variational lower bounds.
- `Papers.arxiv_2407_15027.lambdaUpperMetricMeanDimPot_le_hUpperMetricMeanDimPot`,
  `Papers.arxiv_2407_15027.lambdaLowerMetricMeanDimPot_le_hLowerMetricMeanDimPot`,
  `Papers.arxiv_2407_15027.lambdaUpperMetricMeanDimPot_le_hRomagnoliUpperMetricMeanDimPot`,
  `Papers.arxiv_2407_15027.lambdaLowerMetricMeanDimPot_le_hRomagnoliLowerMetricMeanDimPot`:
  Proposition 3.3 (upper and lower, partition and Romagnoli formulations).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.15027v1`):
- §2.5 (`main.tex` lines 366–382): comparison of variational measure-entropy functionals.
- §3, Proposition 3.3 (`main.tex` lines 505–613): Misiurewicz variational lower bounds on
  multifractal level sets.

## Formalization Notes

- In `main.tex` lines 548–604, the proof selects a single null-boundary partition `ξ(j)` of
  diameter `< ε_j` for the limit measure `μ^{(j)}` and then claims a lower bound for the infimum
  `inf_{diam ξ < ε_j} h_{μ^{(j)}}(f, ξ)` over *all* measurable partitions of diameter `< ε_j`.
  This step is repaired internally by approximating any measurable partition `ξ` of diameter `< ε`
  within arbitrary conditional-entropy tolerance `η > 0` by a `ν`-null-frontier partition of
  diameter `< ε` (giving `gammaScale_le_hScalePot` and
  `lambdaUpperMetricMeanDimPot_le_hUpperMetricMeanDimPot`).
-/

public section

namespace Papers.arxiv_2407_15027

open Dynamics Set Filter Topology Bornology ENNReal MeasureTheory
open scoped NNReal ENNReal MeasureTheory Topology BoundedContinuousFunction

/-! ## Private `EReal` and Scale-Rescaling Helpers -/

section PrivateScaleHelpers

private noncomputable def mulPosRealIsoMis (c : ℝ) (hc : 0 < c) : EReal ≃o EReal where
  toFun a := (c : EReal) * a
  invFun a := ((c⁻¹ : ℝ) : EReal) * a
  left_inv a := by
    cases a <;> simp [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc),
      EReal.mul_top_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hc)),
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc),
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hc)),
      ← EReal.coe_mul, inv_mul_cancel_left₀ hc.ne']
  right_inv a := by
    cases a <;> simp [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc),
      EReal.mul_top_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hc)),
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc),
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hc)),
      ← EReal.coe_mul, mul_inv_cancel_left₀ hc.ne']
  map_rel_iff' {a b} := by
    cases a <;> cases b <;> simp [EReal.mul_top_of_pos (EReal.coe_pos.mpr hc),
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr hc), ← EReal.coe_mul, mul_le_mul_iff_right₀ hc]

private lemma log_one_div_pos_mis {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    0 < Real.log (1 / ε) := by
  rw [one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg h0 h1)

private lemma map_mul_nhdsGT_zero_mis {k : ℝ} (hk : 0 < k) :
    Filter.map (fun ε : ℝ ↦ k * ε) (𝓝[>] 0) = 𝓝[>] 0 := by
  have hle : ∀ {c : ℝ}, 0 < c → Filter.map (fun ε : ℝ ↦ c * ε) (𝓝[>] 0) ≤ 𝓝[>] 0 :=
    fun {c} hc ↦ tendsto_nhdsWithin_iff.mpr
      ⟨by
        have hcont : Continuous (fun ε : ℝ ↦ c * ε) := continuous_const.mul continuous_id'
        simpa [mul_zero] using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
       Eventually.mono self_mem_nhdsWithin fun _ hε ↦ mul_pos hc hε⟩
  refine le_antisymm (hle hk) ?_
  have hid : (fun ε : ℝ ↦ k * (k⁻¹ * ε)) = id := funext fun ε ↦ mul_inv_cancel_left₀ hk.ne' ε
  calc 𝓝[>] (0 : ℝ) = Filter.map (fun ε : ℝ ↦ k * (k⁻¹ * ε)) (𝓝[>] 0) := by
          rw [hid, Filter.map_id]
    _ = Filter.map (fun ε : ℝ ↦ k * ε) (Filter.map (fun ε : ℝ ↦ k⁻¹ * ε) (𝓝[>] 0)) :=
          Filter.map_map.symm
    _ ≤ Filter.map (fun ε : ℝ ↦ k * ε) (𝓝[>] 0) := Filter.map_mono (hle (inv_pos.mpr hk))

private lemma eventually_div_log_five_mul_le (A B : ℝ → EReal)
    (hB_nn : ∀ ε ∈ Ioo (0 : ℝ) (1 / 5), 0 ≤ B ε)
    (hAB : ∀ ε ∈ Ioo (0 : ℝ) (1 / 5), A (5 * ε) ≤ B ε) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      A (5 * ε) / (Real.log (1 / (5 * ε)) : EReal) ≤
        ((1 + δ : ℝ) : EReal) * (B ε / (Real.log (1 / ε) : EReal)) := by
  let η : ℝ := min (1 / 5) (Real.exp (-(1 + 1 / δ) * Real.log 5) / 5)
  filter_upwards [Ioo_mem_nhdsGT (lt_min (by positivity) (by positivity) : 0 < η)] with ε hε
  have hε5 : ε ∈ Ioo (0 : ℝ) (1 / 5) := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have hd₁ : 0 < Real.log (1 / (5 * ε)) :=
    log_one_div_pos_mis (by linarith [hε.1]) (by linarith [hε5.2])
  have hd₂ : 0 < Real.log (1 / ε) := log_one_div_pos_mis hε.1 (by linarith [hε5.2])
  have h5ε : 5 * ε < Real.exp (-(1 + 1 / δ) * Real.log 5) := by
    have hmin := hε.2.trans_le (min_le_right _ _); linarith
  have hratio : Real.log (1 / ε) ≤ (1 + δ) * Real.log (1 / (5 * ε)) := by
    have h1 := Real.log_lt_log (by linarith [hε.1]) h5ε
    rw [Real.log_exp] at h1
    have hlog_gt : (1 + 1 / δ) * Real.log 5 < Real.log (1 / (5 * ε)) := by
      rw [one_div (5 * ε), Real.log_inv]; linarith
    have hmul := mul_lt_mul_of_pos_left hlog_gt hδ
    have hsimpl : δ * ((1 + 1 / δ) * Real.log 5) = δ * Real.log 5 + Real.log 5 := by
      field_simp [hδ.ne']
    have hlog_id : Real.log (1 / ε) = Real.log (1 / (5 * ε)) + Real.log 5 := by
      rw [one_div ε, one_div (5 * ε), Real.log_inv, Real.log_inv,
        Real.log_mul (by norm_num) hε.1.ne', neg_add]; ring
    have hδ5 : 0 < δ * Real.log 5 := mul_pos hδ (Real.log_pos (by norm_num))
    linarith
  refine (EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hd₁.le) (hAB ε hε5)).trans ?_
  have ha := hB_nn ε hε5
  rcases eq_top_or_lt_top (B ε) with htop | hfin
  · rw [htop, EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hd₁) (EReal.coe_ne_top _),
      EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hd₂) (EReal.coe_ne_top _),
      EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity))]
  · obtain ⟨b, hb⟩ : ∃ b : ℝ, B ε = b := by
      cases hB : B ε with
      | top => exact (hfin.ne hB).elim
      | bot => exact (((EReal.bot_lt_coe 0).trans_le ha).ne' hB).elim
      | coe b => exact ⟨b, rfl⟩
    have hb0 : 0 ≤ b := EReal.coe_nonneg.mp (hb ▸ ha)
    rw [hb, ← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_mul, EReal.coe_le_coe_iff,
      div_le_iff₀ hd₁, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hd₂]
    nlinarith

private lemma tendsto_one_add_mul_ereal_mis {L : EReal} (hL : 0 ≤ L) :
    Tendsto (fun m : ℕ ↦ ((1 + 1 / ((m : ℝ) + 1) : ℝ) : EReal) * L) atTop (𝓝 L) := by
  rcases eq_top_or_lt_top L with rfl | hL_top
  · exact tendsto_const_nhds.congr fun m ↦
      (EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity))).symm
  · obtain ⟨r, rfl⟩ : ∃ r : ℝ, L = r := by
      cases h : L with
      | top => exact (hL_top.ne h).elim
      | bot => exact (((EReal.bot_lt_coe 0).trans_le hL).ne' h).elim
      | coe r => exact ⟨r, rfl⟩
    have hlim : Tendsto (fun m : ℕ ↦ (1 + 1 / ((m : ℝ) + 1)) * r) atTop (𝓝 r) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        tendsto_one_div_add_atTop_nhds_zero_nat).mul (tendsto_const_nhds (x := r))
    exact ((continuous_coe_real_ereal.tendsto r).comp hlim).congr fun _ ↦ by
      simp only [Function.comp_apply, EReal.coe_mul]

private lemma limsup_div_log_five_mul_le (A B : ℝ → EReal)
    (hB_nn : ∀ ε ∈ Ioo (0 : ℝ) (1 / 5), 0 ≤ B ε)
    (hAB : ∀ ε ∈ Ioo (0 : ℝ) (1 / 5), A (5 * ε) ≤ B ε) :
    limsup (fun ε : ℝ ↦ A ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) ≤
      limsup (fun ε : ℝ ↦ B ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
  have hcomp : limsup (fun ε : ℝ ↦ A (5 * ε) / (Real.log (1 / (5 * ε)) : EReal)) (𝓝[>] 0) =
      limsup (fun ε : ℝ ↦ A ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
    calc limsup ((fun ε : ℝ ↦ A ε / (Real.log (1 / ε) : EReal)) ∘ fun ε : ℝ ↦ 5 * ε) (𝓝[>] 0)
        = limsup (fun ε : ℝ ↦ A ε / (Real.log (1 / ε) : EReal))
            (Filter.map (fun ε : ℝ ↦ 5 * ε) (𝓝[>] 0)) := by
          simp only [Filter.limsup, Filter.map_map]
      _ = limsup (fun ε : ℝ ↦ A ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
          rw [map_mul_nhdsGT_zero_mis (by positivity)]
  rw [← hcomp]
  have hRHS_nn : 0 ≤ limsup (fun ε : ℝ ↦ B ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
    rw [← limsup_const (f := 𝓝[>] (0 : ℝ)) (0 : EReal)]
    refine limsup_le_limsup ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 5)] with ε hε
    exact EReal.div_nonneg (hB_nn ε hε)
      (EReal.coe_nonneg.mpr (log_one_div_pos_mis hε.1 (by linarith [hε.2])).le)
  refine ge_of_tendsto (tendsto_one_add_mul_ereal_mis hRHS_nn) (Eventually.of_forall fun m ↦ ?_)
  let δ : ℝ := 1 / ((m : ℝ) + 1)
  change limsup (fun ε : ℝ ↦ A (5 * ε) / (Real.log (1 / (5 * ε)) : EReal)) (𝓝[>] 0) ≤
    (mulPosRealIsoMis (1 + δ) (by positivity))
      (limsup (fun ε : ℝ ↦ B ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0))
  rw [(mulPosRealIsoMis (1 + δ) (by positivity)).limsup_apply]
  exact limsup_le_limsup (eventually_div_log_five_mul_le A B hB_nn hAB (by positivity))

private lemma liminf_div_log_five_mul_le (A B : ℝ → EReal)
    (hB_nn : ∀ ε ∈ Ioo (0 : ℝ) (1 / 5), 0 ≤ B ε)
    (hAB : ∀ ε ∈ Ioo (0 : ℝ) (1 / 5), A (5 * ε) ≤ B ε) :
    liminf (fun ε : ℝ ↦ A ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) ≤
      liminf (fun ε : ℝ ↦ B ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
  have hcomp : liminf (fun ε : ℝ ↦ A (5 * ε) / (Real.log (1 / (5 * ε)) : EReal)) (𝓝[>] 0) =
      liminf (fun ε : ℝ ↦ A ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
    calc liminf ((fun ε : ℝ ↦ A ε / (Real.log (1 / ε) : EReal)) ∘ fun ε : ℝ ↦ 5 * ε) (𝓝[>] 0)
        = liminf (fun ε : ℝ ↦ A ε / (Real.log (1 / ε) : EReal))
            (Filter.map (fun ε : ℝ ↦ 5 * ε) (𝓝[>] 0)) := by
          simp only [Filter.liminf, Filter.map_map]
      _ = liminf (fun ε : ℝ ↦ A ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
          rw [map_mul_nhdsGT_zero_mis (by positivity)]
  rw [← hcomp]
  have hRHS_nn : 0 ≤ liminf (fun ε : ℝ ↦ B ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0) := by
    rw [← liminf_const (f := 𝓝[>] (0 : ℝ)) (0 : EReal)]
    refine liminf_le_liminf ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 5)] with ε hε
    exact EReal.div_nonneg (hB_nn ε hε)
      (EReal.coe_nonneg.mpr (log_one_div_pos_mis hε.1 (by linarith [hε.2])).le)
  refine ge_of_tendsto (tendsto_one_add_mul_ereal_mis hRHS_nn) (Eventually.of_forall fun m ↦ ?_)
  let δ : ℝ := 1 / ((m : ℝ) + 1)
  change liminf (fun ε : ℝ ↦ A (5 * ε) / (Real.log (1 / (5 * ε)) : EReal)) (𝓝[>] 0) ≤
    (mulPosRealIsoMis (1 + δ) (by positivity))
      (liminf (fun ε : ℝ ↦ B ε / (Real.log (1 / ε) : EReal)) (𝓝[>] 0))
  rw [(mulPosRealIsoMis (1 + δ) (by positivity)).liminf_apply]
  exact liminf_le_liminf (eventually_div_log_five_mul_le A B hB_nn hAB (by positivity))

private lemma ereal_le_coe_add_of_ofReal_sub_le {r I : ℝ} {a : ℝ≥0∞}
    (hle : ENNReal.ofReal (r - I) ≤ a) :
    (r : EReal) ≤ (a : EReal) + (I : EReal) := by
  have hsub : ((r - I : ℝ) : EReal) ≤ (a : EReal) := by
    calc ((r - I : ℝ) : EReal)
        ≤ ((max (r - I) 0 : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr (le_max_left _ _)
      _ = (ENNReal.ofReal (r - I) : EReal) := (@EReal.coe_ennreal_ofReal (r - I)).symm
      _ ≤ (a : EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle
  calc (r : EReal) = ((r - I + I : ℝ) : EReal) := by rw [sub_add_cancel]
    _ = ((r - I : ℝ) : EReal) + (I : EReal) := EReal.coe_add (r - I) I
    _ ≤ (a : EReal) + (I : EReal) := add_le_add hsub le_rfl

end PrivateScaleHelpers

/-! ## Section 1: Variational Comparison (`hRomagnoli ≤ h`) -/

section RomagnoliComparison

/-- On a compact Borel pseudometric space, for any probability-preserving transformation `(f, μ)`
and scale `ε > 0`, the Romagnoli small-diameter open-cover entropy at scale `5 * ε` is bounded
above by the small-diameter partition entropy at scale `ε`. -/
theorem romagnoliSmallDiamEntropy_five_mul_le_smallDiamPartitionEntropy
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : X → X) (μ : Measure X) [IsProbabilityMeasure μ] (hμ : MeasurePreserving f μ μ)
    {ε : ℝ} (hε : 0 < ε) :
    romagnoliSmallDiamEntropy f μ (5 * ε) ≤ smallDiamPartitionEntropy f μ ε := by
  obtain ⟨𝒰, hcov, hdiam, hleb⟩ :=
    exists_finset_openCover_univ_diam_le_lebesgue_ge (X := X) (show 0 < 4 * ε by positivity)
  have hdiam5 : ∀ U ∈ 𝒰, IsBounded U ∧ Metric.diam U < 5 * ε := fun U hU ↦
    ⟨(hdiam U hU).1, (hdiam U hU).2.trans_lt (by linarith)⟩
  have h𝒰_meas : ∀ U ∈ (𝒰 : Set (Set X)), MeasurableSet U :=
    fun _ hU ↦ (hcov.isOpen hU).measurableSet
  calc romagnoliSmallDiamEntropy f μ (5 * ε)
      ≤ ENNReal.ofReal (romagnoliOpenCoverEntropy f μ (𝒰 : Set (Set X))) :=
        romagnoliSmallDiamEntropy_le_of_openCover f μ hcov hdiam5
    _ ≤ ENNReal.ofReal (openCoverMeasureEntropy f μ (𝒰 : Set (Set X))) :=
        ENNReal.ofReal_le_ofReal
          (hμ.romagnoliOpenCoverEntropy_le_openCoverMeasureEntropy
            𝒰.finite_toSet h𝒰_meas hcov.isSetCover)
    _ ≤ smallDiamPartitionEntropy f μ ε := by
        rw [smallDiamPartitionEntropy_def]
        refine le_iInf₂ fun ξ ⟨hξ_meas, hξ_diam⟩ ↦ ENNReal.ofReal_le_ofReal
          (openCoverMeasureEntropy_le_dynamicalPartitionEntropy f μ hξ_meas fun C hC ↦ ?_)
        have hC_mem : C ∈ ξ.parts := Finset.mem_coe.mp hC
        obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr (ξ.ne_bot hC_mem)
        obtain ⟨U, hU, hball⟩ := hleb x₀
        refine ⟨U, Finset.mem_coe.mpr hU, fun y hy ↦ hball (Metric.mem_ball.mpr ?_)⟩
        rw [show 4 * ε / 4 = ε by ring]
        exact (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ C))
          hy hx₀).trans_lt (hξ_diam C hC_mem)

private lemma hRomagnoliScalePot_five_mul_le_hScalePot_of_nonneg
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : X → X) (φ : X → ℝ) (α : ℝ) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 5))
    {ψ : X → ℝ} (hψ_nn : ∀ x, 0 ≤ ψ x) :
    hRomagnoliScalePot f φ α (5 * ε) ψ ≤ hScalePot f φ α ε ψ := by
  rw [hRomagnoliScalePot_def]
  refine iSup₂_le fun μ hμ ↦ (add_le_add ?_ ?_).trans (le_hScalePot hμ)
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (romagnoliSmallDiamEntropy_five_mul_le_smallDiamPartitionEntropy
        f (μ : Measure X) (mem_invMeasureLevelSet.mp hμ).1 hε.1)
  · rw [EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_right
      (Real.log_le_log (one_div_pos.mpr (by linarith [hε.1]))
        (one_div_le_one_div_of_le hε.1 (by linarith [hε.1])))
      (integral_nonneg hψ_nn)

private lemma nonneg_hScalePot_of_nonempty
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {f : X → X} {φ : X → ℝ} {α : ℝ} (hne : (invMeasureLevelSet f φ α).Nonempty)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {ψ : X → ℝ} (hψ_nn : ∀ x, 0 ≤ ψ x) :
    0 ≤ hScalePot f φ α ε ψ := by
  obtain ⟨μ₀, hμ₀⟩ := hne
  calc (0 : EReal) = 0 + ((0 : ℝ) : EReal) := by simp
    _ ≤ (smallDiamPartitionEntropy f (μ₀ : Measure X) ε : EReal) +
          ((Real.log (1 / ε) * ∫ x, ψ x ∂(μ₀ : Measure X) : ℝ) : EReal) :=
        add_le_add (EReal.coe_ennreal_nonneg _) (EReal.coe_le_coe_iff.mpr
          (mul_nonneg (log_one_div_pos_mis hε0 hε1).le (integral_nonneg hψ_nn)))
    _ ≤ hScalePot f φ α ε ψ := le_hScalePot hμ₀

private lemma exists_nonneg_shift_of_invMeasureLevelSet_nonempty
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    {f : X → X} {φ : X → ℝ} {α : ℝ} (hne : (invMeasureLevelSet f φ α).Nonempty)
    {ψ : X → ℝ} (hψ : Continuous ψ) :
    ∃ C : ℝ, ∀ x : X, 0 ≤ ψ x + C := by
  obtain ⟨μ₀, _⟩ := hne
  have hX_ne : Nonempty X := by
    by_contra hEmp; rw [not_nonempty_iff] at hEmp
    have h1 : (μ₀ : Measure X) Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr hEmp, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨C, hC⟩ := (isCompact_univ.image hψ).isBounded.exists_norm_le
  refine ⟨C, fun x ↦ ?_⟩
  have hx : |ψ x| ≤ C := by simpa [Real.norm_eq_abs] using hC (ψ x) ⟨x, mem_univ x, rfl⟩
  linarith [neg_abs_le (ψ x)]

/-- Upper Romagnoli variational metric mean dimension with potential is bounded above by the upper
partition variational metric mean dimension with potential on any compact Borel pseudometric space
with continuous potential `ψ`. -/
theorem hRomagnoliUpperMetricMeanDimPot_le_hUpperMetricMeanDimPot
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : X → X) (φ : X → ℝ) (α : ℝ) {ψ : X → ℝ} (hψ : Continuous ψ) :
    hRomagnoliUpperMetricMeanDimPot f φ α ψ ≤ hUpperMetricMeanDimPot f φ α ψ := by
  rcases (invMeasureLevelSet f φ α).eq_empty_or_nonempty with hemp | hne
  · have hev : (fun ε : ℝ ↦ hRomagnoliScalePot f φ α ε ψ / (Real.log (1 / ε) : EReal))
        =ᶠ[𝓝[>] 0] fun _ ↦ (⊥ : EReal) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      rw [hRomagnoliScalePot_def, hemp]
      simp only [mem_empty_iff_false, iSup_false, iSup_bot]
      exact EReal.bot_div_of_pos_ne_top
        (EReal.coe_pos.mpr (log_one_div_pos_mis hε.1 hε.2)) (EReal.coe_ne_top _)
    rw [hRomagnoliUpperMetricMeanDimPot_def, limsup_congr hev, limsup_const]; exact bot_le
  · obtain ⟨C, hψ'_nn⟩ := exists_nonneg_shift_of_invMeasureLevelSet_nonempty hne hψ
    let ψ' : X → ℝ := fun x ↦ ψ x + C
    have hψ'_cont : Continuous ψ' := hψ.add continuous_const
    have hnn_le : hRomagnoliUpperMetricMeanDimPot f φ α ψ' ≤ hUpperMetricMeanDimPot f φ α ψ' := by
      rw [hRomagnoliUpperMetricMeanDimPot_def, hUpperMetricMeanDimPot_def]
      exact limsup_div_log_five_mul_le
        (fun ε ↦ hRomagnoliScalePot f φ α ε ψ') (fun ε ↦ hScalePot f φ α ε ψ')
        (fun ε hε ↦ nonneg_hScalePot_of_nonempty hne hε.1 (by linarith [hε.2]) hψ'_nn)
        (fun ε hε ↦ hRomagnoliScalePot_five_mul_le_hScalePot_of_nonneg f φ α hε hψ'_nn)
    have hψ_eq : ψ = fun x ↦ ψ' x + (-C) := by ext x; simp [ψ']
    rw [hψ_eq, hRomagnoliUpperMetricMeanDimPot_add_const f φ α hψ'_cont (-C),
      hUpperMetricMeanDimPot_add_const f φ α hψ'_cont (-C)]
    exact add_le_add hnn_le le_rfl

/-- Lower Romagnoli variational metric mean dimension with potential is bounded above by the lower
partition variational metric mean dimension with potential on any compact Borel pseudometric space
with continuous potential `ψ`. -/
theorem hRomagnoliLowerMetricMeanDimPot_le_hLowerMetricMeanDimPot
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : X → X) (φ : X → ℝ) (α : ℝ) {ψ : X → ℝ} (hψ : Continuous ψ) :
    hRomagnoliLowerMetricMeanDimPot f φ α ψ ≤ hLowerMetricMeanDimPot f φ α ψ := by
  rcases (invMeasureLevelSet f φ α).eq_empty_or_nonempty with hemp | hne
  · have hev : (fun ε : ℝ ↦ hRomagnoliScalePot f φ α ε ψ / (Real.log (1 / ε) : EReal))
        =ᶠ[𝓝[>] 0] fun _ ↦ (⊥ : EReal) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      rw [hRomagnoliScalePot_def, hemp]
      simp only [mem_empty_iff_false, iSup_false, iSup_bot]
      exact EReal.bot_div_of_pos_ne_top
        (EReal.coe_pos.mpr (log_one_div_pos_mis hε.1 hε.2)) (EReal.coe_ne_top _)
    rw [hRomagnoliLowerMetricMeanDimPot_def, liminf_congr hev, liminf_const]; exact bot_le
  · obtain ⟨C, hψ'_nn⟩ := exists_nonneg_shift_of_invMeasureLevelSet_nonempty hne hψ
    let ψ' : X → ℝ := fun x ↦ ψ x + C
    have hψ'_cont : Continuous ψ' := hψ.add continuous_const
    have hnn_le : hRomagnoliLowerMetricMeanDimPot f φ α ψ' ≤ hLowerMetricMeanDimPot f φ α ψ' := by
      rw [hRomagnoliLowerMetricMeanDimPot_def, hLowerMetricMeanDimPot_def]
      exact liminf_div_log_five_mul_le
        (fun ε ↦ hRomagnoliScalePot f φ α ε ψ') (fun ε ↦ hScalePot f φ α ε ψ')
        (fun ε hε ↦ nonneg_hScalePot_of_nonempty hne hε.1 (by linarith [hε.2]) hψ'_nn)
        (fun ε hε ↦ hRomagnoliScalePot_five_mul_le_hScalePot_of_nonneg f φ α hε hψ'_nn)
    have hψ_eq : ψ = fun x ↦ ψ' x + (-C) := by ext x; simp [ψ']
    rw [hψ_eq, hRomagnoliLowerMetricMeanDimPot_add_const f φ α hψ'_cont (-C),
      hLowerMetricMeanDimPot_add_const f φ α hψ'_cont (-C)]
    exact add_le_add hnn_le le_rfl

end RomagnoliComparison

/-! ## Section 2: Null-Frontier Partition Approximation and Weighted Empirical Measures -/

section NullFrontierAndGibbsHelpers

@[instance_reducible]
private noncomputable def bowenMetricSpaceMis {X : Type*} [MetricSpace X] (f : X → X)
    (hf : Continuous f) {q : ℕ} (hq : 1 ≤ q) : MetricSpace X :=
  MetricSpace.ofDistTopology (bowenDist f q)
    (bowenDist_self f q) (bowenDist_comm f q) (bowenDist_triangle f q)
    (fun s ↦ by
      constructor
      · intro hs x hxs
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs x hxs
        refine ⟨r, hr, fun y hy ↦ hball (Metric.mem_ball.mpr ?_)⟩
        rw [dist_comm]
        exact ((bowenDist_one f x y).symm.trans_le (bowenDist_monotone_time f x y hq)).trans_lt hy
      · intro h
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hq)
        rw [isOpen_iff_mem_nhds]
        intro x hxs
        obtain ⟨r, hr, hball⟩ := h x hxs
        have hnhds : (⋂ k : Fin (m + 1), f^[k.1] ⁻¹' Metric.ball (f^[k.1] x) r) ∈ 𝓝 x :=
          Filter.iInter_mem.mpr fun k ↦
            (hf.iterate k.1).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
        refine Filter.mem_of_superset hnhds fun y hy ↦ hball y ?_
        rw [bowenDist_succ, Finset.sup'_lt_iff]
        intro k _; rw [dist_comm]; exact Metric.mem_ball.mp (Set.mem_iInter.mp hy k))
    (fun x y h0 ↦ eq_of_dist_eq_zero (le_antisymm
      (((bowenDist_one f x y).symm.trans_le (bowenDist_monotone_time f x y hq)).trans_eq h0)
      dist_nonneg))

private def nullFrontierAlgebra {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (ν : Measure Y) : Set (Set Y) :=
  {A : Set Y | MeasurableSet A ∧ ν (frontier A) = 0}

private lemma isSetAlgebra_nullFrontierAlgebra {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] (ν : Measure Y) :
    IsSetAlgebra (nullFrontierAlgebra ν) where
  empty_mem := ⟨MeasurableSet.empty, by simp⟩
  compl_mem {_} hA := ⟨hA.1.compl, by rw [frontier_compl]; exact hA.2⟩
  union_mem {A B} hA hB := by
    refine ⟨hA.1.union hB.1, le_antisymm ?_ zero_le⟩
    have hsub : frontier (A ∪ B) ⊆ frontier A ∪ frontier B :=
      (frontier_union_subset A B).trans
        (Set.union_subset (Set.inter_subset_left.trans Set.subset_union_left)
          (Set.inter_subset_right.trans Set.subset_union_right))
    exact ((measure_mono hsub).trans (measure_union_le _ _)).trans_eq (by rw [hA.2, hB.2, add_zero])

private lemma generateFrom_nullFrontierAlgebra {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] :
    MeasurableSpace.generateFrom (nullFrontierAlgebra ν) = ‹MeasurableSpace Y› := by
  refine le_antisymm (MeasurableSpace.generateFrom_le fun _ hA ↦ hA.1) ?_
  refine (BorelSpace.measurable_eq (α := Y)).trans_le ?_
  rw [borel]
  refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
  have hex : ∀ x : U, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      Metric.ball x.1 r ⊆ U ∧ ν (frontier (Metric.ball x.1 r)) = 0 := fun x ↦ by
    obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hU x.1 x.2
    obtain ⟨r, hr, hfr⟩ := exists_null_frontier_thickening ν {x.1} (lt_min hR zero_lt_one)
    exact ⟨r, ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩,
      (Metric.ball_subset_ball (hr.2.le.trans (min_le_left _ _))).trans hsub,
      by simpa [Metric.thickening_singleton] using hfr⟩
  let B : U → Set Y := fun x ↦ Metric.ball x.1 (hex x).choose
  have hB_union : (⋃ x : U, B x) = U :=
    Subset.antisymm (iUnion_subset fun x ↦ (hex x).choose_spec.2.1) fun y hy ↦
      mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hex ⟨y, hy⟩).choose_spec.1.1⟩
  obtain ⟨T, hT_cnt, hT_eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable B (fun _ ↦ Metric.isOpen_ball)
  rw [← hB_union, ← hT_eq]
  exact @MeasurableSet.biUnion Y U (MeasurableSpace.generateFrom (nullFrontierAlgebra ν)) B
    (fun x ↦ x ∈ T) hT_cnt fun x _ ↦ MeasurableSpace.measurableSet_generateFrom
      ⟨Metric.isOpen_ball.measurableSet, (hex x).choose_spec.2.2⟩

private lemma exists_null_frontier_partition_diam_lt_mis {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Finpartition (Set.univ : Set Y),
      (∀ B ∈ R.parts, MeasurableSet B) ∧ (∀ B ∈ R.parts, ν (frontier B) = 0) ∧
      (∀ B ∈ R.parts, Metric.diam B < ε) := by
  have hex_r : ∀ x : Y,
      ∃ r ∈ Set.Ioo (0 : ℝ) (ε / 3), ν (frontier (Metric.ball x r)) = 0 := fun x ↦ by
    obtain ⟨r, hr, hfr⟩ := exists_null_frontier_thickening ν {x} (by positivity : 0 < ε / 3)
    exact ⟨r, hr, by simpa [Metric.thickening_singleton] using hfr⟩
  let V : Y → Set Y := fun x ↦ Metric.ball x (hex_r x).choose
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover V (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hex_r x).choose_spec.1.1⟩)
  let 𝒱 : Set (Set Y) := (F.image V : Set (Set Y))
  have h𝒱_sub : 𝒱 ⊆ nullFrontierAlgebra ν := fun U hU ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hU)
    exact ⟨Metric.isOpen_ball.measurableSet, (hex_r x).choose_spec.2⟩
  have h𝒱_cov : IsSetCover Set.univ 𝒱 := fun y hy ↦ by
    obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp (hFcov hy)
    exact Set.mem_sUnion.mpr ⟨V x, Finset.mem_coe.mpr (Finset.mem_image_of_mem V hxF), hyx⟩
  obtain ⟨R, hR_alg, hR_ref, _⟩ := exists_finpartition_refining_algebra_card
    (isSetAlgebra_nullFrontierAlgebra ν) h𝒱_sub (F.image V).finite_toSet h𝒱_cov
  refine ⟨R, fun B hB ↦ (hR_alg hB).1, fun B hB ↦ (hR_alg hB).2, fun B hB ↦ ?_⟩
  obtain ⟨U, hU, hBU⟩ := hR_ref B hB
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hU)
  have hr := (hex_r x).choose_spec.1
  calc Metric.diam B ≤ Metric.diam (V x) := Metric.diam_mono hBU Metric.isBounded_ball
    _ ≤ 2 * (hex_r x).choose := Metric.diam_ball hr.1.le
    _ < 2 * (ε / 3) := by linarith [hr.2]
    _ < ε := by linarith

private lemma exists_null_frontier_approx_partition_mis {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y] (ν : Measure Y)
    [IsProbabilityMeasure ν] {ε : ℝ} {ξ : Finpartition (Set.univ : Set Y)}
    (hξ_meas : ∀ C ∈ ξ.parts, MeasurableSet C) (hξ_diam : ∀ C ∈ ξ.parts, Metric.diam C < ε)
    {η : ℝ} (hη : 0 < η) :
    ∃ Q : Finpartition (Set.univ : Set Y),
      (∀ D ∈ Q.parts, MeasurableSet D) ∧ (∀ D ∈ Q.parts, ν (frontier D) = 0) ∧
      (∀ D ∈ Q.parts, Metric.diam D < ε) ∧ condPartitionEntropy ν Q ξ ≤ η := by
  have hξ_ne : ξ.parts.Nonempty := ξ.parts_nonempty Set.univ_nonempty.ne_empty
  let maxDiam : ℝ := ξ.parts.sup' hξ_ne Metric.diam
  have hmax_lt : maxDiam < ε := (Finset.sup'_lt_iff hξ_ne).mpr hξ_diam
  have hρ_ex : ∀ C : ξ.parts,
      ∃ ρ ∈ Set.Ioo (0 : ℝ) ((ε - maxDiam) / 3),
        ν (frontier (Metric.thickening ρ C.1)) = 0 :=
    fun C ↦ exists_null_frontier_thickening ν C.1 (by linarith)
  let W : ξ.parts → Set Y := fun C ↦ Metric.thickening (hρ_ex C).choose C.1
  let 𝒱 : Set (Set Y) := Set.range W
  have h𝒱_sub : 𝒱 ⊆ nullFrontierAlgebra ν := by
    rintro _ ⟨C, rfl⟩
    exact ⟨Metric.isOpen_thickening.measurableSet, (hρ_ex C).choose_spec.2⟩
  have hξ_ref : IsCoverRefinement (ξ.parts : Set (Set Y)) 𝒱 := fun C hC ↦
    ⟨W ⟨C, hC⟩, ⟨⟨C, hC⟩, rfl⟩,
      Metric.self_subset_thickening (hρ_ex ⟨C, hC⟩).choose_spec.1.1 C⟩
  have h𝒱_cov : IsSetCover Set.univ 𝒱 := fun x hx ↦ by
    have hsup : (⋃ C ∈ ξ.parts, C) = Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using ξ.sup_parts
    obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ hx)
    obtain ⟨U, hU, hCU⟩ := hξ_ref C hC
    exact Set.mem_sUnion.mpr ⟨U, hU, hCU hxC⟩
  obtain ⟨Q, hQ_alg, hQ_ref, hQ_cond⟩ := exists_algebra_condPartitionEntropy_lt (ν := ν)
    (isSetAlgebra_nullFrontierAlgebra ν) (generateFrom_nullFrontierAlgebra ν)
    h𝒱_sub (Set.finite_range W) h𝒱_cov hξ_meas hξ_ref hη
  refine ⟨Q, fun D hD ↦ (hQ_alg hD).1, fun D hD ↦ (hQ_alg hD).2, fun D hD ↦ ?_, hQ_cond.le⟩
  obtain ⟨_, ⟨C, rfl⟩, hDW⟩ := hQ_ref D hD
  have hρ := (hρ_ex C).choose_spec.1
  calc Metric.diam D
      ≤ Metric.diam (W C) :=
        Metric.diam_mono hDW (isCompact_univ.isBounded.subset (subset_univ _))
    _ ≤ Metric.diam C.1 + 2 * (hρ_ex C).choose := Metric.diam_thickening_le C.1 hρ.1.le
    _ ≤ maxDiam + 2 * ((ε - maxDiam) / 3) :=
        add_le_add (Finset.le_sup' Metric.diam C.2) (by linarith [hρ.2])
    _ < ε := by linarith

private noncomputable def gibbsRawWeight {X : Type*} (f : X → X) (ψ : X → ℝ) (ε : ℝ)
    (n : ℕ) (x : X) : ℝ :=
  Real.exp (birkhoffSum f ψ n x * Real.log (1 / ε))

private noncomputable def gibbsPartSum {X : Type*} (f : X → X) (ψ : X → ℝ) (ε : ℝ)
    (n : ℕ) (C : Finset X) : ℝ :=
  ∑ x ∈ C, gibbsRawWeight f ψ ε n x

private noncomputable def gibbsProbWeight {X : Type*} (f : X → X) (ψ : X → ℝ) (ε : ℝ)
    (n : ℕ) (C : Finset X) (x : X) : ℝ :=
  gibbsRawWeight f ψ ε n x / gibbsPartSum f ψ ε n C

private noncomputable def gibbsMeasure {X : Type*} [MeasurableSpace X] (f : X → X) (ψ : X → ℝ)
    (ε : ℝ) (n : ℕ) (C : Finset X) : Measure X :=
  ∑ x ∈ C, ENNReal.ofReal (gibbsProbWeight f ψ ε n C x) • Measure.dirac x

private noncomputable def empAvgMeasure {X : Type*} [MeasurableSpace X] (f : X → X)
    (σ : Measure X) (n : ℕ) : Measure X :=
  ENNReal.ofReal ((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, σ.map (f^[i])

private lemma gibbsPartSum_pos {X : Type*} (f : X → X) (ψ : X → ℝ) (ε : ℝ) (n : ℕ)
    {C : Finset X} (hC : C.Nonempty) :
    0 < gibbsPartSum f ψ ε n C :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hC

private lemma gibbsProbWeight_pos {X : Type*} (f : X → X) (ψ : X → ℝ) (ε : ℝ) (n : ℕ)
    {C : Finset X} (hC : C.Nonempty) (x : X) :
    0 < gibbsProbWeight f ψ ε n C x :=
  div_pos (Real.exp_pos _) (gibbsPartSum_pos f ψ ε n hC)

private lemma sum_gibbsProbWeight {X : Type*} (f : X → X) (ψ : X → ℝ) (ε : ℝ) (n : ℕ)
    {C : Finset X} (hC : C.Nonempty) :
    ∑ x ∈ C, gibbsProbWeight f ψ ε n C x = 1 := by
  dsimp only [gibbsProbWeight]; rw [← Finset.sum_div]
  exact div_self (gibbsPartSum_pos f ψ ε n hC).ne'

private lemma isProbabilityMeasure_gibbsMeasure {X : Type*} [MeasurableSpace X] (f : X → X)
    (ψ : X → ℝ) (ε : ℝ) (n : ℕ) {C : Finset X} (hC : C.Nonempty) :
    IsProbabilityMeasure (gibbsMeasure f ψ ε n C) := ⟨by
  simp only [gibbsMeasure, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ (gibbsProbWeight_pos f ψ ε n hC x).le),
    sum_gibbsProbWeight f ψ ε n hC, ENNReal.ofReal_one]⟩

private lemma isProbabilityMeasure_empAvgMeasure {X : Type*} [MeasurableSpace X] {f : X → X}
    (hf : Measurable f) {σ : Measure X} [IsProbabilityMeasure σ] {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (empAvgMeasure f σ n) := ⟨by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmap1 : ∀ i ∈ Finset.range n, (σ.map (f^[i])) Set.univ = 1 := fun i _ ↦ by
    rw [Measure.map_apply (hf.iterate i) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  simp only [empAvgMeasure, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl hmap1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hn_pos.le),
    inv_mul_cancel₀ hn_pos.ne', ENNReal.ofReal_one]⟩

private lemma integral_gibbsMeasure {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (f : X → X) (ψ : X → ℝ) (ε : ℝ) (n : ℕ)
    {C : Finset X} (hC : C.Nonempty) {g : X → ℝ} (hg : Continuous g) :
    ∫ y, g y ∂(gibbsMeasure f ψ ε n C) =
      ∑ x ∈ C, gibbsProbWeight f ψ ε n C x * g x := by
  dsimp only [gibbsMeasure]
  rw [integral_finsetSum_measure fun x _ ↦ by
    have hfin : IsFiniteMeasure (ENNReal.ofReal (gibbsProbWeight f ψ ε n C x) • Measure.dirac x) :=
      ⟨by simp [ENNReal.ofReal_lt_top]⟩
    exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (gibbsProbWeight_pos f ψ ε n hC x).le,
    smul_eq_mul, integral_dirac' g x hg.stronglyMeasurable]

private lemma integral_empAvgMeasure_gibbs {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → X} (hf : Continuous f) (ψ : X → ℝ)
    (ε : ℝ) (n : ℕ) {C : Finset X} (hC : C.Nonempty) {g : X → ℝ} (hg : Continuous g) :
    ∫ y, g y ∂(empAvgMeasure f (gibbsMeasure f ψ ε n C) n) =
      (n : ℝ)⁻¹ * ∑ x ∈ C, gibbsProbWeight f ψ ε n C x * birkhoffSum f g n x := by
  let σ : Measure X := gibbsMeasure f ψ ε n C
  have hσ_prob : IsProbabilityMeasure σ := isProbabilityMeasure_gibbsMeasure f ψ ε n hC
  have hmap_prob : ∀ i : ℕ, IsProbabilityMeasure (σ.map (f^[i])) := fun i ↦
    ⟨by rw [Measure.map_apply (hf.iterate i).measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  dsimp only [empAvgMeasure]
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg n)),
    smul_eq_mul, integral_finsetSum_measure fun i _ ↦ by
      have hi_prob : IsProbabilityMeasure (σ.map (f^[i])) := hmap_prob i
      exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)]
  congr 1
  have hstep : ∀ i ∈ Finset.range n,
      ∫ y, g y ∂(σ.map (f^[i])) =
        ∑ x ∈ C, gibbsProbWeight f ψ ε n C x * g (f^[i] x) := fun i _ ↦ by
    rw [integral_map (hf.iterate i).measurable.aemeasurable hg.aestronglyMeasurable]
    exact integral_gibbsMeasure f ψ ε n hC (hg.comp (hf.iterate i))
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.mul_sum, birkhoffSum]

private lemma measurePreserving_of_empAvg_mapClusterPt_mis
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {σ : ℕ → Measure X}
    (hσ : ∀ k, IsProbabilityMeasure (σ k)) {ns : ℕ → ℕ}
    (hns_top : Tendsto ns atTop atTop) {μProb : ℕ → ProbabilityMeasure X}
    (hμ_def : ∀ k : ℕ, (μProb k : Measure X) = empAvgMeasure f (σ k) (ns k))
    {νP : ProbabilityMeasure X} (hcluster : MapClusterPt νP atTop μProb) :
    MeasurePreserving f (νP : Measure X) (νP : Measure X) := by
  let ν : Measure X := (νP : Measure X)
  have isProb_map : ∀ {μ : Measure X} [IsProbabilityMeasure μ] (i : ℕ),
      IsProbabilityMeasure (μ.map (f^[i])) := fun {μ} _ i ↦
    ⟨by rw [Measure.map_apply (hf.iterate i).measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hint_μ : ∀ (k : ℕ) (g : X → ℝ), Continuous g →
      ∫ x, g x ∂(μProb k : Measure X) =
        (ns k : ℝ)⁻¹ * ∑ i ∈ Finset.range (ns k), ∫ x, g (f^[i] x) ∂(σ k) := by
    intro k g hg
    rw [hμ_def k, empAvgMeasure, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg (ns k))),
      smul_eq_mul, integral_finsetSum_measure fun i _ ↦ by
        have hi_prob := @isProb_map (σ k) (hσ k) i
        exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦
      integral_map (hf.iterate i).measurable.aemeasurable hg.aestronglyMeasurable
  refine ⟨hf.measurable, ?_⟩
  have hν_map_prob : IsProbabilityMeasure (ν.map f) := isProb_map 1
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun gb ↦ ?_
  rw [integral_map hf.aemeasurable gb.continuous.aestronglyMeasurable]
  change ∫ y, (gb ∘ f) y ∂νP = ∫ y, gb y ∂νP
  refine ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hf hcluster (g := gb) ?_
  refine squeeze_zero_norm (a := fun k ↦ 2 * ‖gb‖ / (ns k : ℝ)) (fun k ↦ ?_)
    ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp hns_top)
  rw [Real.norm_eq_abs]
  change |(∫ y, (gb ∘ f) y ∂(μProb k : Measure X)) - ∫ y, gb y ∂(μProb k : Measure X)| ≤
    2 * ‖gb‖ / (ns k : ℝ)
  rw [hint_μ k (gb ∘ f) (gb.continuous.comp hf), hint_μ k gb gb.continuous,
    ← mul_sub, ← Finset.sum_sub_distrib]
  dsimp only [Function.comp_apply]
  have hstep_s : ∀ i, (∫ x, gb (f (f^[i] x)) ∂(σ k)) =
      ∫ x, gb (f^[i + 1] x) ∂(σ k) := fun i ↦ by
    congr 1; ext x; rw [Function.iterate_succ_apply']
  simp_rw [hstep_s]
  rw [Finset.sum_range_sub (fun i ↦ ∫ x, gb (f^[i] x) ∂(σ k)) (ns k),
    abs_mul, abs_inv, Nat.abs_cast, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hbd : ∀ i : ℕ, |∫ x, gb (f^[i] x) ∂(σ k)| ≤ ‖gb‖ := fun i ↦ by
    have hσk : IsProbabilityMeasure (σ k) := hσ k
    have hcont : Continuous (fun x ↦ gb (f^[i] x)) := gb.continuous.comp (hf.iterate i)
    calc |∫ x, gb (f^[i] x) ∂(σ k)|
        ≤ ∫ x, |gb (f^[i] x)| ∂(σ k) := abs_integral_le_integral_abs
      _ ≤ ∫ _x, ‖gb‖ ∂(σ k) := integral_mono
          (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).abs
          (integrable_const _) fun x ↦ (Real.norm_eq_abs _).symm ▸ gb.norm_coe_le_norm _
      _ = ‖gb‖ := by simp
  linarith [abs_sub (∫ x, gb (f^[ns k] x) ∂(σ k)) (∫ x, gb (f^[0] x) ∂(σ k)),
    hbd (ns k), hbd 0]

private lemma weighted_partitionEntropy_sep_block_le_empAvg
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {ψ : X → ℝ} (hψ : Continuous ψ)
    {C : Finset X} (hC_ne : C.Nonempty) {q n : ℕ} (hq : 1 ≤ q) (hn : q ≤ n)
    {ε : ℝ} (hC_sep : IsMetricSeparated f Set.univ n ε (C : Set X))
    {P₀ : Finpartition (Set.univ : Set X)} (hP₀_meas : ∀ B ∈ P₀.parts, MeasurableSet B)
    (hP₀_diam : ∀ B ∈ P₀.parts, ∀ x ∈ B, ∀ y ∈ B, dist x y < ε)
    {Q : Finpartition (Set.univ : Set X)} (hQ_meas : ∀ D ∈ Q.parts, MeasurableSet D)
    (hQ_diam : ∀ D ∈ Q.parts, ∀ x ∈ D, ∀ y ∈ D, bowenDist f q x y < ε) :
    Real.log (gibbsPartSum f ψ ε n C) / (n : ℝ) ≤
      partitionEntropy (empAvgMeasure f (gibbsMeasure f ψ ε n C) n) Q / (q : ℝ) +
        2 * (q : ℝ) * Real.log P₀.parts.card / (n : ℝ) +
        Real.log (1 / ε) * ∫ y, ψ y ∂(empAvgMeasure f (gibbsMeasure f ψ ε n C) n) := by
  classical
  let σ : Measure X := gibbsMeasure f ψ ε n C
  have hσ_prob : IsProbabilityMeasure σ := isProbabilityMeasure_gibbsMeasure f ψ ε n hC_ne
  have hP_pos : 0 < gibbsPartSum f ψ ε n C := gibbsPartSum_pos f ψ ε n hC_ne
  have isProb_map : ∀ {μ : Measure X} [IsProbabilityMeasure μ] (i : ℕ),
      IsProbabilityMeasure (μ.map (f^[i])) := fun {μ} _ i ↦
    ⟨by rw [Measure.map_apply (hf.iterate i).measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hmeas_P₀ : ∀ m, ∀ B ∈ (P₀.dynamicalRefinement f m).parts, MeasurableSet B := fun m _ ↦
    P₀.measurableSet_of_mem_dynamicalRefinement hP₀_meas hf.measurable m
  have hmeas_Qq : ∀ m, ∀ D ∈ (Q.dynamicalRefinement (f^[q]) m).parts, MeasurableSet D :=
    fun m _ ↦ Q.measurableSet_of_mem_dynamicalRefinement hQ_meas (hf.iterate q).measurable m
  have hblocks_Q : ∀ (m : ℕ) (μ : Measure X) [IsProbabilityMeasure μ],
      partitionEntropy μ (Q.dynamicalRefinement (f^[q]) m) ≤
        ∑ l ∈ Finset.range m, partitionEntropy (μ.map (f^[l * q])) Q := by
    intro m
    induction m with
    | zero => intro μ _; simp
    | succ m ih =>
      intro μ _
      have hprobq := isProb_map (μ := μ) q
      have hmpq : MeasurePreserving (f^[q]) μ (μ.map (f^[q])) := ⟨(hf.iterate q).measurable, rfl⟩
      rw [Finpartition.dynamicalRefinement_succ]
      have hstep : partitionEntropy μ (Q ⊓ (Q.dynamicalRefinement (f^[q]) m).preimage (f^[q])) ≤
          partitionEntropy μ Q +
            partitionEntropy (μ.map (f^[q])) (Q.dynamicalRefinement (f^[q]) m) := by
        rw [← hmpq.partitionEntropy_preimage (hmeas_Qq m)]
        exact partitionEntropy_inf_le_add hQ_meas
          (fun _ ↦ Finpartition.measurableSet_of_mem_preimage (hmeas_Qq m)
            (hf.iterate q).measurable)
      refine hstep.trans ((add_le_add le_rfl (@ih (μ.map (f^[q])) hprobq)).trans_eq ?_)
      rw [Finset.sum_range_succ']
      simp only [zero_mul, Function.iterate_zero, Measure.map_id, add_comm]
      congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Measure.map_map (hf.iterate (l * q)).measurable (hf.iterate q).measurable,
        ← Function.iterate_add, show l * q + q = (l + 1) * q by ring]
  let Sψ : ℝ := Real.log (1 / ε) * ∑ x ∈ C, gibbsProbWeight f ψ ε n C x * birkhoffSum f ψ n x
  have h_offset : ∀ j : ℕ, j < q →
      Real.log (gibbsPartSum f ψ ε n C) ≤
        (∑ l ∈ Finset.range ((n - j) / q), partitionEntropy (σ.map (f^[j + l * q])) Q) +
          2 * (q : ℝ) * Real.log P₀.parts.card + Sψ := fun j hj ↦ by
    let a : ℕ := (n - j) / q
    let r : ℕ := n - (j + a * q)
    have hr_lt : r < q := by
      have h1 : n - j < (a + 1) * q := by rw [mul_comm]; exact Nat.lt_mul_div_succ (n - j) hq
      have h2 : (a + 1) * q = a * q + q := by ring
      omega
    let Rj : Finpartition (Set.univ : Set X) :=
      P₀.dynamicalRefinement f j ⊓
        ((Q.dynamicalRefinement (f^[q]) a).preimage (f^[j]) ⊓
          (P₀.dynamicalRefinement f r).preimage (f^[j + a * q]))
    have hRj_meas_mid : ∀ D ∈ ((Q.dynamicalRefinement (f^[q]) a).preimage (f^[j])).parts,
        MeasurableSet D :=
      fun _ ↦ Finpartition.measurableSet_of_mem_preimage (hmeas_Qq a) (hf.iterate j).measurable
    have hRj_meas_tail : ∀ D ∈ ((P₀.dynamicalRefinement f r).preimage (f^[j + a * q])).parts,
        MeasurableSet D :=
      fun _ ↦ Finpartition.measurableSet_of_mem_preimage (hmeas_P₀ r)
        (hf.iterate (j + a * q)).measurable
    have hRj_meas : ∀ D ∈ Rj.parts, MeasurableSet D :=
      fun _ ↦ Finpartition.measurableSet_of_mem_inf (hmeas_P₀ j)
        (fun _ ↦ Finpartition.measurableSet_of_mem_inf hRj_meas_mid hRj_meas_tail)
    have hat_most_one : ∀ D ∈ Rj.parts, ∀ x ∈ C, ∀ y ∈ C, x ∈ D → y ∈ D → x = y := by
      intro D hD x hx y hy hxD hyD
      by_contra hne
      obtain ⟨k, hk_lt_n, hdist_ge⟩ := hC_sep.2 hx hy hne
      obtain ⟨D_pre, hD_pre, hsub_pre⟩ := (inf_le_left : Rj ≤ P₀.dynamicalRefinement f j) hD
      obtain ⟨D_mid, hD_mid, hsub_mid⟩ :=
        (inf_le_right.trans inf_le_left : Rj ≤ (Q.dynamicalRefinement (f^[q]) a).preimage (f^[j]))
          hD
      obtain ⟨D_tail, hD_tail, hsub_tail⟩ :=
        (inf_le_right.trans inf_le_right :
          Rj ≤ (P₀.dynamicalRefinement f r).preimage (f^[j + a * q])) hD
      have hdist_lt : dist (f^[k] x) (f^[k] y) < ε := by
        by_cases hk1 : k < j
        · obtain ⟨B, hB, hDB⟩ := exists_subset_preimage_of_mem_dynamicalRefinement hk1 hD_pre
          exact hP₀_diam B hB _ (hDB (hsub_pre hxD)) _ (hDB (hsub_pre hyD))
        · by_cases hk2 : k < j + a * q
          · have hk_ge_j : j ≤ k := not_lt.mp hk1
            let l : ℕ := (k - j) / q
            let s : ℕ := (k - j) % q
            have hl_lt : l < a := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
            have hs_lt : s < q := Nat.mod_lt (k - j) hq
            have hk_eq : s + l * q + j = k := by
              have hdivmod := Nat.div_add_mod (k - j) q
              have hmul_c : q * ((k - j) / q) = ((k - j) / q) * q := mul_comm _ _
              dsimp only [l, s]; omega
            obtain ⟨_, E_mid, hE_mid, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD_mid
            obtain ⟨B, hB, hEB⟩ := exists_subset_preimage_of_mem_dynamicalRefinement hl_lt hE_mid
            have hbow : bowenDist f q ((f^[q])^[l] (f^[j] x)) ((f^[q])^[l] (f^[j] y)) < ε :=
              hQ_diam B hB _ (hEB (hsub_mid hxD)) _ (hEB (hsub_mid hyD))
            obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
            rw [bowenDist_succ, Finset.sup'_lt_iff] at hbow
            have hs_step := hbow ⟨s, hs_lt⟩ (Finset.mem_univ _)
            dsimp only at hs_step
            have hx_it : f^[s] ((f^[q' + 1])^[l] (f^[j] x)) = f^[k] x := by
              rw [← Function.iterate_mul, mul_comm (q' + 1) l, ← Function.iterate_add_apply,
                ← Function.iterate_add_apply, hk_eq]
            have hy_it : f^[s] ((f^[q' + 1])^[l] (f^[j] y)) = f^[k] y := by
              rw [← Function.iterate_mul, mul_comm (q' + 1) l, ← Function.iterate_add_apply,
                ← Function.iterate_add_apply, hk_eq]
            rwa [hx_it, hy_it] at hs_step
          · have hk_ge : j + a * q ≤ k := not_lt.mp hk2
            obtain ⟨_, E_tail, hE_tail, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD_tail
            obtain ⟨B, hB, hEB⟩ :=
              exists_subset_preimage_of_mem_dynamicalRefinement (by omega : k - (j + a * q) < r)
                hE_tail
            have hfx : f^[k - (j + a * q)] (f^[j + a * q] x) ∈ B := hEB (hsub_tail hxD)
            have hfy : f^[k - (j + a * q)] (f^[j + a * q] y) ∈ B := hEB (hsub_tail hyD)
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk_ge] at hfx hfy
            exact hP₀_diam B hB _ hfx _ hfy
      exact not_lt_of_ge hdist_ge hdist_lt
    have hσ_real : ∀ D ∈ Rj.parts,
        σ.real D = ∑ x ∈ C, if x ∈ D then gibbsProbWeight f ψ ε n C x else 0 := fun D hD ↦ by
      have hDm : MeasurableSet D := hRj_meas D hD
      rw [Measure.real]
      simp only [σ, gibbsMeasure, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hDm]
      rw [ENNReal.toReal_sum fun x _ ↦ by
        by_cases hx : x ∈ D <;> simp [hx, ENNReal.ofReal_ne_top]]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ D
      · simp [hx, ENNReal.toReal_ofReal (gibbsProbWeight_pos f ψ ε n hC_ne x).le]
      · simp [hx]
    have hsup_Rj : (⋃ D ∈ Rj.parts, D) = Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using Rj.sup_parts
    have hex_atom : ∀ x : X, ∃ D ∈ Rj.parts, x ∈ D := fun x ↦
      let ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.mp (hsup_Rj.symm ▸ Set.mem_univ x); ⟨D, hD, hxD⟩
    let atom : X → Set X := fun x ↦ (hex_atom x).choose
    have hatom_mem : ∀ x, atom x ∈ Rj.parts := fun x ↦ (hex_atom x).choose_spec.1
    have hatom_in : ∀ x, x ∈ atom x := fun x ↦ (hex_atom x).choose_spec.2
    have hatom_inj : Set.InjOn atom (C : Set X) := fun x hx y hy hxy ↦
      hat_most_one (atom x) (hatom_mem x) x hx y hy (hatom_in x) (hxy ▸ hatom_in y)
    have hσ_atom : ∀ x ∈ C, σ.real (atom x) = gibbsProbWeight f ψ ε n C x := fun x hx ↦ by
      rw [hσ_real (atom x) (hatom_mem x), Finset.sum_eq_single x]
      · simp [hatom_in x]
      · intro y hy hne
        simp [show y ∉ atom x from fun hyin ↦
          hne (hat_most_one (atom x) (hatom_mem x) y hy x hx hyin (hatom_in x))]
      · exact fun hnot ↦ False.elim (hnot hx)
    have hH_eq : partitionEntropy σ Rj + Sψ = Real.log (gibbsPartSum f ψ ε n C) := by
      have hH_sum : partitionEntropy σ Rj =
          ∑ x ∈ C, Real.negMulLog (gibbsProbWeight f ψ ε n C x) := by
        rw [partitionEntropy_def,
          ← Finset.sum_subset (Finset.image_subset_iff.mpr fun x _ ↦ hatom_mem x)]
        · rw [Finset.sum_image (fun x hx y hy hxy ↦ hatom_inj hx hy hxy)]
          exact Finset.sum_congr rfl fun x hx ↦ congrArg Real.negMulLog (hσ_atom x hx)
        · intro D hD hnot
          have hzero : σ.real D = 0 := by
            rw [hσ_real D hD]
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            have hxnot : x ∉ D := fun hxD ↦ hnot (Finset.mem_image.mpr ⟨x, hx, by_contra fun hne ↦
              Set.disjoint_left.mp (Rj.disjoint (hatom_mem x) hD hne) (hatom_in x) hxD⟩)
            simp [hxnot]
          rw [hzero, Real.negMulLog_zero]
      rw [hH_sum]; dsimp only [Sψ]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have hterm : ∀ x ∈ C,
          Real.negMulLog (gibbsProbWeight f ψ ε n C x) +
            Real.log (1 / ε) * (gibbsProbWeight f ψ ε n C x * birkhoffSum f ψ n x) =
            gibbsProbWeight f ψ ε n C x * Real.log (gibbsPartSum f ψ ε n C) := fun x _ ↦ by
        rw [Real.negMulLog]
        have hlog_p : Real.log (gibbsProbWeight f ψ ε n C x) =
            birkhoffSum f ψ n x * Real.log (1 / ε) - Real.log (gibbsPartSum f ψ ε n C) := by
          dsimp only [gibbsProbWeight, gibbsRawWeight]
          rw [Real.log_div (Real.exp_pos _).ne' hP_pos.ne', Real.log_exp]
        rw [hlog_p]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_gibbsProbWeight f ψ ε n hC_ne, one_mul]
    have hprobj := isProb_map (μ := σ) j
    have hprobjaq := isProb_map (μ := σ) (j + a * q)
    have hmp_j : MeasurePreserving (f^[j]) σ (σ.map (f^[j])) := ⟨(hf.iterate j).measurable, rfl⟩
    have hmp_jaq : MeasurePreserving (f^[j + a * q]) σ (σ.map (f^[j + a * q])) :=
      ⟨(hf.iterate (j + a * q)).measurable, rfl⟩
    have hsub1 : partitionEntropy σ Rj ≤
        partitionEntropy σ (P₀.dynamicalRefinement f j) +
          (partitionEntropy (σ.map (f^[j])) (Q.dynamicalRefinement (f^[q]) a) +
            partitionEntropy (σ.map (f^[j + a * q])) (P₀.dynamicalRefinement f r)) := by
      refine (partitionEntropy_inf_le_add (hmeas_P₀ j)
        (fun _ ↦ Finpartition.measurableSet_of_mem_inf hRj_meas_mid hRj_meas_tail)).trans
        (add_le_add le_rfl ?_)
      rw [← hmp_j.partitionEntropy_preimage (hmeas_Qq a),
        ← hmp_jaq.partitionEntropy_preimage (hmeas_P₀ r)]
      exact partitionEntropy_inf_le_add hRj_meas_mid hRj_meas_tail
    have hmid_le : partitionEntropy (σ.map (f^[j])) (Q.dynamicalRefinement (f^[q]) a) ≤
        ∑ l ∈ Finset.range a, partitionEntropy (σ.map (f^[j + l * q])) Q :=
      (@hblocks_Q a (σ.map (f^[j])) hprobj).trans_eq <| Finset.sum_congr rfl fun l _ ↦ by
        rw [Measure.map_map (hf.iterate (l * q)).measurable (hf.iterate j).measurable,
          ← Function.iterate_add, add_comm (l * q) j]
    have hj_bd : partitionEntropy σ (P₀.dynamicalRefinement f j) ≤
        (q : ℝ) * Real.log P₀.parts.card :=
      (partitionEntropy_dynamicalRefinement_le hf.measurable hP₀_meas j σ).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) (Real.log_natCast_nonneg _))
    have hr_bd : partitionEntropy (σ.map (f^[j + a * q])) (P₀.dynamicalRefinement f r) ≤
        (q : ℝ) * Real.log P₀.parts.card :=
      (@partitionEntropy_dynamicalRefinement_le X _ f hf.measurable P₀ hP₀_meas r _ hprobjaq).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr_lt.le) (Real.log_natCast_nonneg _))
    linarith
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hn1 : 1 ≤ n := hq.trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let μn : Measure X := empAvgMeasure f σ n
  have hsum_j : (q : ℝ) * Real.log (gibbsPartSum f ψ ε n C) ≤
      (∑ i ∈ Finset.range n, partitionEntropy (σ.map (f^[i])) Q) +
        (q : ℝ) * (2 * (q : ℝ) * Real.log P₀.parts.card) + (q : ℝ) * Sψ := by
    have h1 := Finset.sum_le_sum fun j (hj : j ∈ Finset.range q) ↦
      h_offset j (Finset.mem_range.mp hj)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    refine h1.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
    let S : Finset (Σ _ : ℕ, ℕ) :=
      (Finset.range q).sigma fun j ↦ Finset.range ((n - j) / q)
    let φidx : (Σ _ : ℕ, ℕ) → ℕ := fun p ↦ p.1 + p.2 * q
    have hφ_inj : Set.InjOn φidx (S : Set (Σ _ : ℕ, ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hj₁ : p₁.1 < q := Finset.mem_range.mp (Finset.mem_sigma.mp hp₁).1
      have hj₂ : p₂.1 < q := Finset.mem_range.mp (Finset.mem_sigma.mp hp₂).1
      have hmod : p₁.1 = p₂.1 := by
        simpa [φidx, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj₁,
          Nat.mod_eq_of_lt hj₂] using congrArg (· % q) heq
      exact Sigma.ext hmod (heq_of_eq <|
        Nat.eq_of_mul_eq_mul_right hq (by dsimp [φidx] at heq; omega))
    have hφ_sub : S.image φidx ⊆ Finset.range n := by
      intro i hi; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
      have hj : p.1 < q := Finset.mem_range.mp (Finset.mem_sigma.mp hp).1
      have hl : p.2 < (n - p.1) / q := Finset.mem_range.mp (Finset.mem_sigma.mp hp).2
      have hmul : (p.2 + 1) * q ≤ n - p.1 :=
        (Nat.mul_le_mul_right q hl).trans (by rw [mul_comm]; exact Nat.mul_div_le (n - p.1) q)
      have h2 : (p.2 + 1) * q = p.2 * q + q := by ring
      rw [Finset.mem_range]; dsimp [φidx]; omega
    rw [show ∑ j ∈ Finset.range q, ∑ l ∈ Finset.range ((n - j) / q),
        partitionEntropy (σ.map (f^[j + l * q])) Q =
        ∑ p ∈ S, partitionEntropy (σ.map (f^[φidx p])) Q
        from Finset.sum_sigma' ..,
      ← Finset.sum_image (f := fun i ↦ partitionEntropy (σ.map (f^[i])) Q)
        (fun p₁ h₁ p₂ h₂ heq ↦ hφ_inj h₁ h₂ heq)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hφ_sub fun i _ _ ↦
      @partitionEntropy_nonneg X _ _ (isProb_map i) _
  have hconc : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, partitionEntropy (σ.map (f^[i])) Q ≤
      partitionEntropy μn Q := by
    simp_rw [partitionEntropy_def]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun D _ ↦ ?_
    have havg : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (σ.map (f^[i])).real D = μn.real D := by
      simp_rw [Measure.real]
      simp only [μn, empAvgMeasure, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hn_pos.le)]
      congr 1; refine (ENNReal.toReal_sum fun i _ ↦ ?_).symm
      have hi_prob := isProb_map (μ := σ) i; exact measure_ne_top _ D
    have hjensen := Real.concaveOn_negMulLog.le_map_sum (t := Finset.range n)
      (w := fun _ ↦ (n : ℝ)⁻¹) (p := fun i ↦ (σ.map (f^[i])).real D)
      (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne'])
      (fun _ _ ↦ measureReal_nonneg)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen; rwa [havg] at hjensen
  have hint_ψ : (n : ℝ)⁻¹ * Sψ = Real.log (1 / ε) * ∫ y, ψ y ∂μn := by
    dsimp only [μn, σ, Sψ]
    rw [integral_empAvgMeasure_gibbs hf ψ ε n hC_ne hψ]; ring
  have hmul1 : (n : ℝ)⁻¹ * ((q : ℝ) * Real.log (gibbsPartSum f ψ ε n C)) ≤
      partitionEntropy μn Q + (q : ℝ) * (2 * (q : ℝ) * Real.log P₀.parts.card / (n : ℝ)) +
        (q : ℝ) * (Real.log (1 / ε) * ∫ y, ψ y ∂μn) := by
    have h := mul_le_mul_of_nonneg_left hsum_j (inv_nonneg.mpr hn_pos.le)
    rw [mul_add, mul_add] at h
    have hlast1 : (n : ℝ)⁻¹ * ((q : ℝ) * (2 * (q : ℝ) * Real.log P₀.parts.card)) =
        (q : ℝ) * (2 * (q : ℝ) * Real.log P₀.parts.card / (n : ℝ)) := by ring
    have hlast2 : (n : ℝ)⁻¹ * ((q : ℝ) * Sψ) =
        (q : ℝ) * (Real.log (1 / ε) * ∫ y, ψ y ∂μn) := by
      calc (n : ℝ)⁻¹ * ((q : ℝ) * Sψ) = (q : ℝ) * ((n : ℝ)⁻¹ * Sψ) := by ring
        _ = (q : ℝ) * (Real.log (1 / ε) * ∫ y, ψ y ∂μn) := by rw [hint_ψ]
    linarith
  have hdivq := div_le_div_of_nonneg_right hmul1 hq_pos.le
  have hL : (n : ℝ)⁻¹ * ((q : ℝ) * Real.log (gibbsPartSum f ψ ε n C)) / (q : ℝ) =
      Real.log (gibbsPartSum f ψ ε n C) / (n : ℝ) := by field_simp [hn_pos.ne', hq_pos.ne']
  have hR : (partitionEntropy μn Q +
      (q : ℝ) * (2 * (q : ℝ) * Real.log P₀.parts.card / (n : ℝ)) +
      (q : ℝ) * (Real.log (1 / ε) * ∫ y, ψ y ∂μn)) / (q : ℝ) =
      partitionEntropy μn Q / (q : ℝ) +
        2 * (q : ℝ) * Real.log P₀.parts.card / (n : ℝ) +
        Real.log (1 / ε) * ∫ y, ψ y ∂μn := by field_simp [hq_pos.ne']
  linarith

end NullFrontierAndGibbsHelpers

/-! ## Section 3: Fixed-Scale Weighted Misiurewicz Theorem and Proposition 3.3 -/

section WeightedMisiurewicz

/-- Fixed-scale weighted Misiurewicz theorem on multifractal level sets: on a compact Borel metric
space `X` with continuous `f : X → X`, continuous observables `φ, ψ : X → ℝ`, scale `0 < ε`,
and any real threshold `r` with `(r : EReal) < gammaScale f φ α ε ψ`, there exists an `f`-invariant
Borel probability measure `ν ∈ invMeasureLevelSet f φ α` simultaneously witnessing both the
small-diameter partition-entropy and Romagnoli small-diameter open-cover-entropy lower bounds at
scale `ε`. -/
theorem exists_invMeasureLevelSet_ge_of_lt_gammaScale
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {φ : X → ℝ} (hφ : Continuous φ)
    {α ε : ℝ} (hε0 : 0 < ε) {ψ : X → ℝ} (hψ : Continuous ψ)
    {r : ℝ} (hr : (r : EReal) < gammaScale f φ α ε ψ) :
    ∃ ν : ProbabilityMeasure X,
      ν ∈ invMeasureLevelSet f φ α ∧
      (r : EReal) ≤
        (smallDiamPartitionEntropy f (ν : Measure X) ε : EReal) +
          ((Real.log (1 / ε) * ∫ x, ψ x ∂(ν : Measure X) : ℝ) : EReal) ∧
      (r : EReal) ≤
        (romagnoliSmallDiamEntropy f (ν : Measure X) ε : EReal) +
          ((Real.log (1 / ε) * ∫ x, ψ x ∂(ν : Measure X) : ℝ) : EReal) := by
  classical
  have hex_step : ∀ k : ℕ, ∃ (n : ℕ) (C : Finset X),
      k + 1 ≤ n ∧
      IsMetricSeparated f (approxLevelSet f φ α (1 / ((k : ℝ) + 1)) n) n ε C ∧
      C.Nonempty ∧
      r < Real.log (gibbsPartSum f ψ ε n C) / (n : ℝ) := fun k ↦ by
    let δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    have hlt_liminf : (r : EReal) <
        liminf (fun n : ℕ ↦ (levelSepSum f φ α δ n ε ψ).log / (n : EReal)) atTop := by
      have hgamma := hr; rw [gammaScale_def] at hgamma
      exact hgamma.trans_le (iInf₂_le δ hδ)
    obtain ⟨n, hn_ge, hn_gt⟩ :=
      ((eventually_ge_atTop (k + 1)).and (eventually_lt_of_lt_liminf hlt_liminf)).exists
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [(@EReal.coe_natCast n).symm] at hn_gt
    have hlog_gt : ((r * (n : ℝ) : ℝ) : EReal) < (levelSepSum f φ α δ n ε ψ).log := by
      cases hval : (levelSepSum f φ α δ n ε ψ).log with
      | bot =>
        rw [hval, EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hn_pos) (EReal.coe_ne_top _)]
          at hn_gt
        exact (not_lt_bot hn_gt).elim
      | top => exact EReal.coe_lt_top _
      | coe v =>
        rw [hval, ← EReal.coe_div, EReal.coe_lt_coe_iff, lt_div_iff₀ hn_pos] at hn_gt
        exact EReal.coe_lt_coe_iff.mpr hn_gt
    have hsep_gt : ENNReal.ofReal (Real.exp (r * (n : ℝ))) < levelSepSum f φ α δ n ε ψ := by
      have hexp_nle : ¬ Real.exp (r * (n : ℝ)) ≤ 0 := not_le.mpr (Real.exp_pos _)
      have hlog_lhs : (ENNReal.ofReal (Real.exp (r * (n : ℝ)))).log =
          ((r * (n : ℝ) : ℝ) : EReal) := by
        rw [ENNReal.log_ofReal, ite_eq_right_iff.mpr fun h ↦ (hexp_nle h).elim, Real.log_exp]
      rw [← hlog_lhs] at hlog_gt
      exact ENNReal.log_strictMono.lt_iff_lt.mp hlog_gt
    rw [levelSepSum_def, lt_iSup_iff] at hsep_gt
    obtain ⟨C, hC_gt⟩ := hsep_gt
    rw [lt_iSup_iff] at hC_gt
    obtain ⟨hC_sep, hsum_gt⟩ := hC_gt
    have hsum_eq : (∑ x ∈ C, potWeight f ε 0 ψ x n) =
        ENNReal.ofReal (gibbsPartSum f ψ ε n C) := by
      dsimp only [gibbsPartSum, gibbsRawWeight]
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [potWeight_def]
    rw [hsum_eq] at hsum_gt
    have hP_pos : 0 < gibbsPartSum f ψ ε n C :=
      ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans hsum_gt)
    have hC_ne : C.Nonempty := by
      rcases C.eq_empty_or_nonempty with rfl | hne
      · simp [gibbsPartSum] at hP_pos
      · exact hne
    have hr_lt_div : r < Real.log (gibbsPartSum f ψ ε n C) / (n : ℝ) := by
      rw [lt_div_iff₀ hn_pos, ← Real.log_exp (r * (n : ℝ))]
      exact Real.log_lt_log (Real.exp_pos _) ((ENNReal.ofReal_lt_ofReal_iff hP_pos).mp hsum_gt)
    exact ⟨n, C, hn_ge, hC_sep, hC_ne, hr_lt_div⟩
  let ns : ℕ → ℕ := fun k ↦ (hex_step k).choose
  let Cs : ℕ → Finset X := fun k ↦ (hex_step k).choose_spec.choose
  have hns_ge : ∀ k : ℕ, k + 1 ≤ ns k := fun k ↦ (hex_step k).choose_spec.choose_spec.1
  have hns_ge1 : ∀ k : ℕ, 1 ≤ ns k := fun k ↦ by have hk := hns_ge k; omega
  have hns_top : Tendsto ns atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (Nat.le_add_right k 1).trans (hns_ge k)) tendsto_id
  have hCs_sep : ∀ k : ℕ,
      IsMetricSeparated f (approxLevelSet f φ α (1 / ((k : ℝ) + 1)) (ns k)) (ns k) ε (Cs k) :=
    fun k ↦ (hex_step k).choose_spec.choose_spec.2.1
  have hCs_ne : ∀ k : ℕ, (Cs k).Nonempty :=
    fun k ↦ (hex_step k).choose_spec.choose_spec.2.2.1
  have hCs_lb : ∀ k : ℕ, r < Real.log (gibbsPartSum f ψ ε (ns k) (Cs k)) / (ns k : ℝ) :=
    fun k ↦ (hex_step k).choose_spec.choose_spec.2.2.2
  have hX_ne : Nonempty X := ⟨(hCs_ne 0).choose⟩
  let σ : ℕ → Measure X := fun k ↦ gibbsMeasure f ψ ε (ns k) (Cs k)
  have hσ_prob : ∀ k : ℕ, IsProbabilityMeasure (σ k) :=
    fun k ↦ isProbabilityMeasure_gibbsMeasure f ψ ε (ns k) (hCs_ne k)
  let μSeq : ℕ → Measure X := fun k ↦ empAvgMeasure f (σ k) (ns k)
  have hμSeq_prob : ∀ k : ℕ, IsProbabilityMeasure (μSeq k) := fun k ↦ by
    have hσk := hσ_prob k
    exact isProbabilityMeasure_empAvgMeasure hf.measurable (hns_ge1 k)
  let μProb : ℕ → ProbabilityMeasure X := fun k ↦ ⟨μSeq k, hμSeq_prob k⟩
  obtain ⟨νP, _, hcluster⟩ := isCompact_univ.exists_mapClusterPt
    (u := μProb) (f := atTop) (by simp)
  obtain ⟨ℱ, hℱ_le, hℱ_lim⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  let ν : Measure X := (νP : Measure X)
  have hν_inv : MeasurePreserving f ν ν :=
    measurePreserving_of_empAvg_mapClusterPt_mis hf hσ_prob hns_top (fun _ ↦ rfl) hcluster
  have hν_φ : ∫ x, φ x ∂ν = α := by
    let φb : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨φ, hφ⟩
    have hlim1 : Tendsto (fun k ↦ ∫ x, φ x ∂(μSeq k)) ℱ (𝓝 (∫ x, φ x ∂ν)) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hℱ_lim) φb
    have hlim2 : Tendsto (fun k ↦ ∫ x, φ x ∂(μSeq k)) atTop (𝓝 α) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hη
      refine ⟨K, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      have hint_eq : ∫ x, φ x ∂(μSeq k) =
          ∑ x ∈ Cs k, gibbsProbWeight f ψ ε (ns k) (Cs k) x *
            birkhoffAverage ℝ f φ (ns k) x := by
        dsimp only [μSeq, σ]
        rw [integral_empAvgMeasure_gibbs hf ψ ε (ns k) (hCs_ne k) hφ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by simp only [birkhoffAverage, smul_eq_mul]; ring
      have hdiff_eq : (∫ x, φ x ∂(μSeq k)) - α =
          ∑ x ∈ Cs k, gibbsProbWeight f ψ ε (ns k) (Cs k) x *
            (birkhoffAverage ℝ f φ (ns k) x - α) := by
        calc (∫ x, φ x ∂(μSeq k)) - α
            = (∑ x ∈ Cs k, gibbsProbWeight f ψ ε (ns k) (Cs k) x *
                birkhoffAverage ℝ f φ (ns k) x) -
              (∑ x ∈ Cs k, gibbsProbWeight f ψ ε (ns k) (Cs k) x) * α := by
              rw [hint_eq, sum_gibbsProbWeight f ψ ε (ns k) (hCs_ne k), one_mul]
          _ = ∑ x ∈ Cs k, gibbsProbWeight f ψ ε (ns k) (Cs k) x *
                (birkhoffAverage ℝ f φ (ns k) x - α) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hsub_P := (isMetricSeparated_iff.mp (hCs_sep k)).1
      have habs_le : |(∫ x, φ x ∂(μSeq k)) - α| ≤ 1 / ((k : ℝ) + 1) := by
        rw [hdiff_eq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ x ∈ Cs k,
              |gibbsProbWeight f ψ ε (ns k) (Cs k) x * (birkhoffAverage ℝ f φ (ns k) x - α)|
            ≤ ∑ x ∈ Cs k, gibbsProbWeight f ψ ε (ns k) (Cs k) x * (1 / ((k : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun x hx ↦ ?_
              have hpos_w := gibbsProbWeight_pos f ψ ε (ns k) (hCs_ne k) x
              rw [abs_mul, abs_of_pos hpos_w]
              exact mul_le_mul_of_nonneg_left (mem_approxLevelSet.mp (hsub_P hx)).le hpos_w.le
          _ = (∑ x ∈ Cs k, gibbsProbWeight f ψ ε (ns k) (Cs k) x) * (1 / ((k : ℝ) + 1)) :=
              (Finset.sum_mul _ _ _).symm
          _ = 1 / ((k : ℝ) + 1) := by rw [sum_gibbsProbWeight f ψ ε (ns k) (hCs_ne k), one_mul]
      have h1_le : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      exact (habs_le.trans h1_le).trans_lt hK
    exact tendsto_nhds_unique hlim1 (hlim2.mono_left hℱ_le)
  have hν_mem : νP ∈ invMeasureLevelSet f φ α := mem_invMeasureLevelSet.mpr ⟨hν_inv, hν_φ⟩
  obtain ⟨P₀, hP₀_meas, _, hP₀_diam_m⟩ := exists_null_frontier_partition_diam_lt_mis ν hε0
  have hP₀_diam : ∀ B ∈ P₀.parts, ∀ x ∈ B, ∀ y ∈ B, dist x y < ε := fun B hB x hx y hy ↦
    (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (Set.subset_univ B))
      hx hy).trans_lt (hP₀_diam_m B hB)
  let I : ℝ := Real.log (1 / ε) * ∫ x, ψ x ∂ν
  have hψ_lim : Tendsto (fun k ↦ ∫ x, ψ x ∂(μSeq k)) ℱ (𝓝 (∫ x, ψ x ∂ν)) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hℱ_lim)
      (BoundedContinuousFunction.mkOfCompact ⟨ψ, hψ⟩)
  have hcore_Q : ∀ {q : ℕ}, 1 ≤ q → ∀ {Q : Finpartition (Set.univ : Set X)},
      (∀ D ∈ Q.parts, MeasurableSet D) → (∀ D ∈ Q.parts, ν (frontier D) = 0) →
      (∀ D ∈ Q.parts, ∀ x ∈ D, ∀ y ∈ D, bowenDist f q x y < ε) →
      r - I ≤ partitionEntropy ν Q / (q : ℝ) := by
    intro q hq Q hQ_meas hQ_fr hQ_diam
    have hH_tendsto : Tendsto (fun k ↦ partitionEntropy (μSeq k) Q)
        ℱ (𝓝 (partitionEntropy ν Q)) := by
      simp_rw [partitionEntropy_def]
      refine tendsto_finsetSum _ fun D hD ↦ ?_
      have hfrD : νP (frontier D) = 0 := NNReal.eq <| by
        change ((ν (frontier D)).toNNReal : ℝ) = 0; rw [hQ_fr D hD]; simp
      have hreal_lim : Tendsto (fun k ↦ ((μProb k D : ℝ≥0) : ℝ))
          ℱ (𝓝 ((νP D : ℝ≥0) : ℝ)) :=
        (NNReal.continuous_coe.tendsto _).comp
          (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hℱ_lim hfrD)
      exact (Real.continuous_negMulLog.tendsto _).comp hreal_lim
    have hrhs_tendsto : Tendsto (fun k ↦
        partitionEntropy (μSeq k) Q / (q : ℝ) +
          2 * (q : ℝ) * Real.log P₀.parts.card / (ns k : ℝ) +
          Real.log (1 / ε) * ∫ x, ψ x ∂(μSeq k))
        ℱ (𝓝 (partitionEntropy ν Q / (q : ℝ) + I)) := by
      have h1 : Tendsto (fun k ↦ partitionEntropy (μSeq k) Q / (q : ℝ) +
          2 * (q : ℝ) * Real.log P₀.parts.card / (ns k : ℝ))
          ℱ (𝓝 (partitionEntropy ν Q / (q : ℝ))) := by
        simpa using (hH_tendsto.div_const (q : ℝ)).add
          (((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp hns_top).mono_left
            hℱ_le)
      exact h1.add (hψ_lim.const_mul (Real.log (1 / ε)))
    have hr_le : r ≤ partitionEntropy ν Q / (q : ℝ) + I :=
      ge_of_tendsto hrhs_tendsto <| by
        filter_upwards [hℱ_le (hns_top.eventually (eventually_ge_atTop q))] with k hqk
        have hsep_univ : IsMetricSeparated f Set.univ (ns k) ε (Cs k) :=
          ⟨subset_univ _, (hCs_sep k).2⟩
        exact (hCs_lb k).le.trans (weighted_partitionEntropy_sep_block_le_empAvg hf hψ
          (hCs_ne k) hq hqk hsep_univ hP₀_meas hP₀_diam hQ_meas hQ_diam)
    linarith
  have hpart_bound : ENNReal.ofReal (r - I) ≤ smallDiamPartitionEntropy f ν ε := by
    rw [smallDiamPartitionEntropy_def]
    refine le_iInf₂ fun ξ ⟨hξ_meas, hξ_diam⟩ ↦ ENNReal.ofReal_le_ofReal ?_
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨Q, hQ_meas, hQ_fr, hQ_diam_m, hQ_cond⟩ :=
      exists_null_frontier_approx_partition_mis ν hξ_meas hξ_diam hη
    have hQ_diam_pt : ∀ D ∈ Q.parts, ∀ x ∈ D, ∀ y ∈ D, dist x y < ε := fun D hD x hx y hy ↦
      (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (Set.subset_univ D))
        hx hy).trans_lt (hQ_diam_m D hD)
    have hQ_dyn_fr : ∀ q : ℕ, ∀ D ∈ (Q.dynamicalRefinement f q).parts, ν (frontier D) = 0 := by
      intro q
      induction q with
      | zero =>
        intro D hD
        rw [Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hD), frontier_univ,
          measure_empty]
      | succ q ih =>
        intro D hD
        rw [Finpartition.dynamicalRefinement_succ] at hD
        obtain ⟨_, B, C, ⟨hB, _, hC⟩, rfl⟩ := by
          simpa [Finpartition.parts_inf, Set.bot_eq_empty] using hD
        have hfr_pre : ν (frontier (f ⁻¹' C)) = 0 := le_antisymm
          ((measure_mono (hf.frontier_preimage_subset C)).trans_eq <|
            (hν_inv.measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet).trans
              (ih C hC)) zero_le
        exact le_antisymm ((((measure_mono (frontier_inter_subset _ _)).trans
          (measure_union_le _ _)).trans (add_le_add (measure_mono Set.inter_subset_left)
            (measure_mono Set.inter_subset_right))).trans_eq
              (by rw [hQ_fr B hB, hfr_pre, add_zero])) zero_le
    have h_le_dynQ : r - I ≤ dynamicalPartitionEntropy f ν Q := by
      refine ge_of_tendsto (hν_inv.tendsto_partitionEntropy_div hQ_meas)
        ((eventually_ge_atTop 1).mono fun q hq ↦ hcore_Q hq
          (fun _ ↦ Q.measurableSet_of_mem_dynamicalRefinement hQ_meas hf.measurable q)
          (hQ_dyn_fr q) fun D hD x hx y hy ↦ ?_)
      obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
      rw [bowenDist_succ, Finset.sup'_lt_iff]
      intro i _
      obtain ⟨C, hC, hDC⟩ := exists_subset_preimage_of_mem_dynamicalRefinement i.2 hD
      exact hQ_diam_pt C hC _ (hDC hx) _ (hDC hy)
    have hdyn_le : dynamicalPartitionEntropy f ν Q ≤ dynamicalPartitionEntropy f ν ξ + η :=
      (hν_inv.dynamicalPartitionEntropy_le_add hξ_meas hQ_meas).trans (by linarith)
    linarith
  have hbowen_q : ∀ {q : ℕ}, 1 ≤ q → ∀ {r' : ℝ}, r' < ε →
      ∀ {ξ : Finpartition (Set.univ : Set X)}, (∀ C ∈ ξ.parts, MeasurableSet C) →
        (∀ C ∈ ξ.parts, ∀ x ∈ C, ∀ y ∈ C, bowenDist f q x y ≤ r') →
        r - I ≤ partitionEntropy ν ξ / (q : ℝ) := by
    intro q hq r' hr' ξ hξ_meas hξ_diam
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hξ_diam_q : ∀ C ∈ ξ.parts,
        @Metric.diam X (bowenMetricSpaceMis f hf hq).toPseudoMetricSpace C < ε := fun C hC ↦ by
      rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · let _ : MetricSpace X := bowenMetricSpaceMis f hf hq; simpa using hε0
      · have hr'0 : 0 ≤ r' :=
          (bowenDist_nonneg f q x₀ x₀).trans (hξ_diam C hC x₀ hx₀ x₀ hx₀)
        have hbd : ∀ x ∈ C, ∀ y ∈ C,
            @dist X (bowenMetricSpaceMis f hf hq).toDist x y ≤ r' := hξ_diam C hC
        let _ : MetricSpace X := bowenMetricSpaceMis f hf hq
        exact (Metric.diam_le_of_forall_dist_le hr'0 hbd).trans_lt hr'
    obtain ⟨Q, hQ_meas, hQ_fr, hQ_diam_q, hQ_cond⟩ :=
      @exists_null_frontier_approx_partition_mis X (bowenMetricSpaceMis f hf hq)
        inferInstance inferInstance _ inferInstance ν _
        ε ξ hξ_meas hξ_diam_q (q * η) (mul_pos hq_pos hη)
    have hQ_diam_pt : ∀ D ∈ Q.parts, ∀ x ∈ D, ∀ y ∈ D, bowenDist f q x y < ε := by
      intro D hD x hx y hy
      change @dist X (bowenMetricSpaceMis f hf hq).toDist x y < ε
      let _ : MetricSpace X := bowenMetricSpaceMis f hf hq
      exact (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (Set.subset_univ D))
        hx hy).trans_lt (hQ_diam_q D hD)
    have h_le_Q : r - I ≤ partitionEntropy ν Q / (q : ℝ) :=
      hcore_Q hq hQ_meas hQ_fr hQ_diam_pt
    have hQ_le_ξ : partitionEntropy ν Q ≤ partitionEntropy ν ξ + q * η := by
      have h1 : partitionEntropy ν Q ≤ partitionEntropy ν (Q ⊓ ξ) :=
        partitionEntropy_anti (fun _ ↦ Finpartition.measurableSet_of_mem_inf hQ_meas hξ_meas)
          inf_le_left
      have h2 : partitionEntropy ν (Q ⊓ ξ) = partitionEntropy ν ξ + condPartitionEntropy ν Q ξ := by
        rw [condPartitionEntropy_def]; ring
      linarith
    have hdiv_le : partitionEntropy ν Q / (q : ℝ) ≤ partitionEntropy ν ξ / (q : ℝ) + η := by
      calc partitionEntropy ν Q / (q : ℝ)
          ≤ (partitionEntropy ν ξ + q * η) / (q : ℝ) :=
            div_le_div_of_nonneg_right hQ_le_ξ hq_pos.le
        _ = partitionEntropy ν ξ / (q : ℝ) + η := by
            rw [add_div, mul_div_cancel_left₀ _ hq_pos.ne']
    linarith
  have hrom_bound : ENNReal.ofReal (r - I) ≤ romagnoliSmallDiamEntropy f ν ε := by
    rw [romagnoliSmallDiamEntropy_def]
    refine le_iInf₂ fun 𝒰 ⟨hcov, hdiam⟩ ↦ ENNReal.ofReal_le_ofReal ?_
    obtain ⟨x₀⟩ := hX_ne
    have h𝒰_ne : 𝒰.Nonempty := by
      obtain ⟨U, hU, _⟩ := Set.mem_sUnion.mp (hcov.isSetCover (Set.mem_univ x₀))
      exact ⟨U, Finset.mem_coe.mp hU⟩
    let r' : ℝ := 𝒰.sup' h𝒰_ne Metric.diam
    have hr'_lt : r' < ε := (Finset.sup'_lt_iff h𝒰_ne).mpr fun U hU ↦ (hdiam U hU).2
    have h𝒰_fin : (𝒰 : Set (Set X)).Finite := 𝒰.finite_toSet
    have h𝒰_meas : ∀ U ∈ (𝒰 : Set (Set X)), MeasurableSet U :=
      fun _ hU ↦ (hcov.isOpen hU).measurableSet
    have hstat_ge : ∀ q : ℕ, 1 ≤ q →
        r - I ≤ openCoverStaticEntropy ν (dynSetCover f (𝒰 : Set (Set X)) q) / (q : ℝ) :=
      fun q hq ↦ by
        have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
        rw [le_div_iff₀ hq_pos]
        have hUq_fin := dynSetCover_finite (f := f) h𝒰_fin q
        have hUq_meas := dynSetCover_measurable hf.measurable h𝒰_meas q
        have hUq_cov : IsSetCover Set.univ (dynSetCover f (𝒰 : Set (Set X)) q) :=
          hcov.isSetCover.dynSetCover_univ (T := f) Set.univ q
        obtain ⟨ξ₀, hξ₀, href₀, _⟩ :=
          exists_finpartition_refining_cover_card hUq_fin hUq_meas hUq_cov
        rw [openCoverStaticEntropy_def]
        refine le_csInf ⟨_, ξ₀, hξ₀, href₀, rfl⟩ fun _ ⟨ξ, hξ_meas, href, hEq⟩ ↦ hEq ▸ ?_
        have hξ_bowen : ∀ C ∈ ξ.parts, ∀ x ∈ C, ∀ y ∈ C, bowenDist f q x y ≤ r' := by
          intro C hC x hx y hy
          obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
          obtain ⟨E, hE, hCE⟩ := href C (Finset.mem_coe.mpr hC)
          obtain ⟨A, hA, rfl⟩ := mem_dynSetCover_succ_iff.mp hE
          rw [bowenDist_succ, Finset.sup'_le_iff]
          intro i _
          have hxi : f^[i.1] x ∈ A i := Set.mem_iInter.mp (hCE hx) i
          have hyi : f^[i.1] y ∈ A i := Set.mem_iInter.mp (hCE hy) i
          have hAi_mem : A i ∈ 𝒰 := Finset.mem_coe.mp (hA i)
          exact (Metric.dist_le_diam_of_mem (hdiam (A i) hAi_mem).1 hxi hyi).trans
            (Finset.le_sup' Metric.diam hAi_mem)
        exact (le_div_iff₀ hq_pos).mp (hbowen_q hq hr'_lt hξ_meas hξ_bowen)
    exact ge_of_tendsto (hν_inv.tendsto_openCoverStaticEntropy_div h𝒰_fin h𝒰_meas hcov.isSetCover)
      ((eventually_ge_atTop 1).mono hstat_ge)
  exact ⟨νP, hν_mem, ereal_le_coe_add_of_ofReal_sub_le hpart_bound,
    ereal_le_coe_add_of_ofReal_sub_le hrom_bound⟩

/-- Fixed-scale separated-pressure lower bound for `hScalePot` on a compact Borel metric space with
continuous `f, φ, ψ` and `0 < ε`. -/
theorem gammaScale_le_hScalePot
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {φ : X → ℝ} (hφ : Continuous φ)
    (α : ℝ) {ε : ℝ} (hε0 : 0 < ε) {ψ : X → ℝ} (hψ : Continuous ψ) :
    gammaScale f φ α ε ψ ≤ hScalePot f φ α ε ψ := by
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  rcases eq_bot_or_bot_lt y with rfl | _
  · exact bot_le
  obtain ⟨r, hy_lt_r, hr_lt⟩ := EReal.exists_between_coe_real hy
  obtain ⟨ν, hν_mem, hr_le, _⟩ :=
    exists_invMeasureLevelSet_ge_of_lt_gammaScale hf hφ hε0 hψ hr_lt
  exact hy_lt_r.le.trans (hr_le.trans (le_hScalePot hν_mem))

/-- Fixed-scale separated-pressure lower bound for `hRomagnoliScalePot` on a compact Borel metric
space with continuous `f, φ, ψ` and `0 < ε`. -/
theorem gammaScale_le_hRomagnoliScalePot
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {φ : X → ℝ} (hφ : Continuous φ)
    (α : ℝ) {ε : ℝ} (hε0 : 0 < ε) {ψ : X → ℝ} (hψ : Continuous ψ) :
    gammaScale f φ α ε ψ ≤ hRomagnoliScalePot f φ α ε ψ := by
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  rcases eq_bot_or_bot_lt y with rfl | _
  · exact bot_le
  obtain ⟨r, hy_lt_r, hr_lt⟩ := EReal.exists_between_coe_real hy
  obtain ⟨ν, hν_mem, _, hr_le⟩ :=
    exists_invMeasureLevelSet_ge_of_lt_gammaScale hf hφ hε0 hψ hr_lt
  exact hy_lt_r.le.trans (hr_le.trans (le_hRomagnoliScalePot hν_mem))

/-- Fixed-scale spanning-pressure lower bound for `hScalePot` on a compact Borel metric space with
continuous `f, φ, ψ` and `0 < ε`. -/
theorem lambdaScale_le_hScalePot
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {φ : X → ℝ} (hφ : Continuous φ)
    (α : ℝ) {ε : ℝ} (hε0 : 0 < ε) {ψ : X → ℝ} (hψ : Continuous ψ) :
    lambdaScale f φ α ε ψ ≤ hScalePot f φ α ε ψ :=
  (lambdaScale_le_gammaScale hf φ α hε0 ψ).trans (gammaScale_le_hScalePot hf hφ α hε0 hψ)

/-- Fixed-scale spanning-pressure lower bound for `hRomagnoliScalePot` on a compact Borel metric
space with continuous `f, φ, ψ` and `0 < ε`. -/
theorem lambdaScale_le_hRomagnoliScalePot
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {φ : X → ℝ} (hφ : Continuous φ)
    (α : ℝ) {ε : ℝ} (hε0 : 0 < ε) {ψ : X → ℝ} (hψ : Continuous ψ) :
    lambdaScale f φ α ε ψ ≤ hRomagnoliScalePot f φ α ε ψ :=
  (lambdaScale_le_gammaScale hf φ α hε0 ψ).trans
    (gammaScale_le_hRomagnoliScalePot hf hφ α hε0 hψ)

/-- Upper level-set spanning metric mean dimension with potential is bounded above by the upper
partition variational metric mean dimension with potential for any continuous map `f : X → X` and
continuous observables `φ, ψ : X → ℝ` on a compact Borel metric space. -/
theorem lambdaUpperMetricMeanDimPot_le_hUpperMetricMeanDimPot
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {φ : X → ℝ} (hφ : Continuous φ)
    (α : ℝ) {ψ : X → ℝ} (hψ : Continuous ψ) :
    lambdaUpperMetricMeanDimPot f φ α ψ ≤ hUpperMetricMeanDimPot f φ α ψ := by
  rw [lambdaUpperMetricMeanDimPot_def, hUpperMetricMeanDimPot_def]
  refine limsup_le_limsup ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact EReal.div_le_div_right_of_nonneg
    (EReal.coe_nonneg.mpr (log_one_div_pos_mis hε.1 hε.2).le)
    (lambdaScale_le_hScalePot hf hφ α hε.1 hψ)

/-- Lower level-set spanning metric mean dimension with potential is bounded above by the lower
partition variational metric mean dimension with potential for any continuous map `f : X → X` and
continuous observables `φ, ψ : X → ℝ` on a compact Borel metric space. -/
theorem lambdaLowerMetricMeanDimPot_le_hLowerMetricMeanDimPot
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {φ : X → ℝ} (hφ : Continuous φ)
    (α : ℝ) {ψ : X → ℝ} (hψ : Continuous ψ) :
    lambdaLowerMetricMeanDimPot f φ α ψ ≤ hLowerMetricMeanDimPot f φ α ψ := by
  rw [lambdaLowerMetricMeanDimPot_def, hLowerMetricMeanDimPot_def]
  refine liminf_le_liminf ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact EReal.div_le_div_right_of_nonneg
    (EReal.coe_nonneg.mpr (log_one_div_pos_mis hε.1 hε.2).le)
    (lambdaScale_le_hScalePot hf hφ α hε.1 hψ)

/-- Upper level-set spanning metric mean dimension with potential is bounded above by the upper
Romagnoli variational metric mean dimension with potential for any continuous map `f : X → X` and
continuous observables `φ, ψ : X → ℝ` on a compact Borel metric space. -/
theorem lambdaUpperMetricMeanDimPot_le_hRomagnoliUpperMetricMeanDimPot
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {φ : X → ℝ} (hφ : Continuous φ)
    (α : ℝ) {ψ : X → ℝ} (hψ : Continuous ψ) :
    lambdaUpperMetricMeanDimPot f φ α ψ ≤ hRomagnoliUpperMetricMeanDimPot f φ α ψ := by
  rw [lambdaUpperMetricMeanDimPot_def, hRomagnoliUpperMetricMeanDimPot_def]
  refine limsup_le_limsup ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact EReal.div_le_div_right_of_nonneg
    (EReal.coe_nonneg.mpr (log_one_div_pos_mis hε.1 hε.2).le)
    (lambdaScale_le_hRomagnoliScalePot hf hφ α hε.1 hψ)

/-- Lower level-set spanning metric mean dimension with potential is bounded above by the lower
Romagnoli variational metric mean dimension with potential for any continuous map `f : X → X` and
continuous observables `φ, ψ : X → ℝ` on a compact Borel metric space. -/
theorem lambdaLowerMetricMeanDimPot_le_hRomagnoliLowerMetricMeanDimPot
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {φ : X → ℝ} (hφ : Continuous φ)
    (α : ℝ) {ψ : X → ℝ} (hψ : Continuous ψ) :
    lambdaLowerMetricMeanDimPot f φ α ψ ≤ hRomagnoliLowerMetricMeanDimPot f φ α ψ := by
  rw [lambdaLowerMetricMeanDimPot_def, hRomagnoliLowerMetricMeanDimPot_def]
  refine liminf_le_liminf ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  exact EReal.div_le_div_right_of_nonneg
    (EReal.coe_nonneg.mpr (log_one_div_pos_mis hε.1 hε.2).le)
    (lambdaScale_le_hRomagnoliScalePot hf hφ α hε.1 hψ)

end WeightedMisiurewicz

end Papers.arxiv_2407_15027

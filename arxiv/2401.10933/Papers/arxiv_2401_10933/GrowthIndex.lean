

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On the class of almost
   subadditive weight functions", arXiv:2401.10933, https://arxiv.org/abs/2401.10933, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128682. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10933.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Intrinsic Properties of the Growth Index and the Integral Transform

Fundamental properties of weight functions, the growth property `(P_{ω, γ})`, the growth index
`γ(ω)`, the integral transform `κ_ω`, and power-substituted weights `ω^{1/s}`, characterizing
positivity `γ(ω) > 0`, strong non-quasianalyticity `γ(ω) > 1`, invariance under asymptotic
equivalence, and consequences of (non-)quasianalyticity.

## Main declarations

* `Ultradifferentiable.IsWeightFun.eventually_pos`,
  `Ultradifferentiable.IsWeightFun.weightDominates_iff_exists_linear_bound`,
  `Ultradifferentiable.IsWeightFun.hasOmega1_iff_exists_linear_bound`.
* `Ultradifferentiable.IsWeightFun.hasGrowthProp_iff_exists_eventually_le`,
  `Ultradifferentiable.IsWeightFun.hasGrowthProp_iff_limsup_ennreal`,
  `Ultradifferentiable.IsWeightFun.hasGrowthProp_mono`,
  `Ultradifferentiable.IsWeightFun.hasGrowthProp_of_nonpos`,
  `Ultradifferentiable.ofReal_le_growthIndex`, `Ultradifferentiable.growthIndex_le_iff`,
  `Ultradifferentiable.IsWeightFun.hasGrowthProp_of_lt_growthIndex`.
* `Ultradifferentiable.IsWeightFun.growthIndex_pos_iff_hasOmega1`,
  `Ultradifferentiable.IsBMTWeight.growthIndex_pos`,
  `Ultradifferentiable.IsWeightFun.one_lt_growthIndex_iff_hasStrongNonQuasianalytic`.
* `Ultradifferentiable.kappaWeight_zero`, `Ultradifferentiable.kappaWeight_eq_mul_integral_Ioi`,
  `Ultradifferentiable.IsWeightFun.integrableOn_kappaWeight_iff`,
  `Ultradifferentiable.IsWeightFun.le_kappaWeight`,
  `Ultradifferentiable.IsWeightFun.isWeightFun_kappaWeight`,
  `Ultradifferentiable.IsWeightFun.concaveOn_kappaWeight`,
  `Ultradifferentiable.IsWeightFun.isSubadditiveWeight_kappaWeight`,
  `Ultradifferentiable.IsWeightFun.continuousOn_kappaWeight`,
  `Ultradifferentiable.IsWeightFun.hasStrongNonQuasianalytic_iff_weightEquiv_kappaWeight`,
  `Ultradifferentiable.IsWeightFun.exists_equiv_subadditive_of_hasStrongNonQuasianalytic`.
* `Ultradifferentiable.IsWeightFun.rpowWeight`,
  `Ultradifferentiable.IsNormalizedWeightFun.rpowWeight`,
  `Ultradifferentiable.IsWeightFun.hasGrowthProp_rpowWeight_iff`,
  `Ultradifferentiable.IsWeightFun.growthIndex_rpowWeight`,
  `Ultradifferentiable.IsBMTWeight.rpowWeight`,
  `Ultradifferentiable.IsWeightFun.hasGrowthProp_iff_of_weightEquiv`,
  `Ultradifferentiable.WeightEquiv.growthIndex_eq`.
* `Ultradifferentiable.IsWeightFun.growthIndex_le_one_of_isQuasianalyticWeightFun`,
  `Ultradifferentiable.IsWeightFun.hasOmega5_of_isNonQuasianalyticWeightFun`,
  `Ultradifferentiable.IsWeightFun.hasOmega2_of_isNonQuasianalyticWeightFun`.

## Source correspondence

Sections 2.1–2.3 of `Comparisonweightfunction.tex`:
`\label{weightfctdef}`, `\label{growthsection}`, `\label{growthindexsect}`,
`\label{secondcomprem}`, `\label{fctkappa}`, `\label{powersubform}`, `\label{quasianalyticrem}`.

-/

open Asymptotics Filter Function MeasureTheory Order Topology
open Ultradifferentiable

namespace Papers.arxiv_2401_10933

namespace Ultradifferentiable

@[expose] public section

/-! ### Eventual positivity and global affine bounds -/

/-- Every weight function is eventually strictly positive as `t → +∞`. -/
theorem IsWeightFun.eventually_pos {ω : ℝ → ℝ} (hω : IsWeightFun ω) : ∀ᶠ t in atTop, 0 < ω t :=
  hω.tendsto_atTop.eventually_gt_atTop 0

private lemma IsWeightFun.eventually_one_le {ω : ℝ → ℝ} (hω : IsWeightFun ω) :
    ∀ᶠ t in atTop, 1 ≤ ω t := hω.tendsto_atTop.eventually_ge_atTop 1

private lemma IsWeightFun.comp_mul_left {ω : ℝ → ℝ} (hω : IsWeightFun ω) {a : ℝ} (ha : 0 < a) :
    IsWeightFun (fun t ↦ ω (a * t)) :=
  (isWeightFun_iff _).mpr ⟨fun _ ht ↦ hω.nonneg (mul_nonneg ha.le ht),
    fun _ hs _ _ hst ↦ hω.le_of_le (mul_nonneg ha.le hs) (mul_le_mul_of_nonneg_left hst ha.le),
    hω.tendsto_atTop.comp (tendsto_id.const_mul_atTop ha)⟩

/-- For weight functions `σ` and `τ`, asymptotic dominance `σ ≼ τ` (`τ = O(σ)` at `+∞`) holds if
and only if there exists `C ≥ 1` such that `τ t ≤ C * σ t + C` for all `t ≥ 0`. -/
theorem IsWeightFun.weightDominates_iff_exists_linear_bound {σ τ : ℝ → ℝ} (hσ : IsWeightFun σ)
    (hτ : IsWeightFun τ) : WeightDominates σ τ ↔ ∃ C ≥ 1, ∀ t ≥ 0, τ t ≤ C * σ t + C := by
  rw [weightDominates_iff, isBigO_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨C, _, hC⟩ ↦ ⟨2 * C, ?_⟩⟩
  · obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hc
    let C : ℝ := max (max c 1) (τ (max T₀ 0))
    refine ⟨C, (le_max_right c 1).trans (le_max_left _ _), fun t ht ↦ ?_⟩
    have hσ_nn : 0 ≤ σ t := hσ.nonneg ht
    rcases le_total t (max T₀ 0) with ht_le | ht_ge
    · have h1 : τ t ≤ C := (hτ.le_of_le ht ht_le).trans (le_max_right _ _)
      have hC_nn : 0 ≤ C := zero_le_one.trans ((le_max_right c 1).trans (le_max_left _ _))
      nlinarith
    · have hnorm := hT₀ t ((le_max_left T₀ 0).trans ht_ge)
      rw [Real.norm_of_nonneg (hτ.nonneg ht), Real.norm_of_nonneg hσ_nn] at hnorm
      have hmul : c * σ t ≤ C * σ t :=
        mul_le_mul_of_nonneg_right ((le_max_left c 1).trans (le_max_left _ _)) hσ_nn
      have hC_nn : 0 ≤ C := zero_le_one.trans ((le_max_right c 1).trans (le_max_left _ _))
      linarith
  · filter_upwards [eventually_ge_atTop (0 : ℝ), hσ.eventually_one_le] with t ht hσ1
    rw [Real.norm_of_nonneg (hτ.nonneg ht), Real.norm_of_nonneg (hσ.nonneg ht)]
    have := hC t ht; nlinarith

/-- For a weight function `ω`, condition `(ω_1)` holds if and only if there exists `L ≥ 1` such
that `ω (2 * t) ≤ L * ω t + L` for all `t ≥ 0`. -/
theorem IsWeightFun.hasOmega1_iff_exists_linear_bound {ω : ℝ → ℝ} (hω : IsWeightFun ω) :
    HasOmega1 ω ↔ ∃ L ≥ 1, ∀ t ≥ 0, ω (2 * t) ≤ L * ω t + L := by
  rw [hasOmega1_iff, ← weightDominates_iff]
  exact hω.weightDominates_iff_exists_linear_bound (hω.comp_mul_left zero_lt_two)

/-! ### Characterizations and monotonicity of `(P_{ω, γ})` and `γ(ω)` -/

/-- For a weight function `ω`, the growth property `HasGrowthProp ω γ` holds if and only if there
exist `K > 1` and `c < K` such that `ω (K ^ γ * t) ≤ c * ω t` eventually as `t → +∞`. -/
theorem IsWeightFun.hasGrowthProp_iff_exists_eventually_le {ω : ℝ → ℝ} (hω : IsWeightFun ω)
    {γ : ℝ} : HasGrowthProp ω γ ↔ ∃ K > 1, ∃ c < K, ∀ᶠ t in atTop, ω (K ^ γ * t) ≤ c * ω t := by
  rw [hasGrowthProp_iff]
  refine ⟨fun ⟨K, hK, hbdd, hlim⟩ ↦ ?_, fun ⟨K, hK, c, hcK, hev⟩ ↦ ?_⟩
  · let L := Filter.limsup (fun t ↦ ω (K ^ γ * t) / ω t) atTop
    let c : ℝ := (max L 0 + K) / 2
    have hmax_lt : max L 0 < K := max_lt hlim (zero_lt_one.trans hK)
    have hLc : L < c := by have := le_max_left L 0; dsimp [c]; linarith
    refine ⟨K, hK, c, by dsimp [c]; linarith, ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt hLc hbdd, hω.eventually_pos] with t ht hpos
    exact ((div_lt_iff₀ hpos).mp ht).le
  · have hKpos : 0 < K ^ γ := Real.rpow_pos_of_pos (zero_lt_one.trans hK) γ
    have hev_div : ∀ᶠ t in atTop, 0 ≤ ω (K ^ γ * t) / ω t ∧ ω (K ^ γ * t) / ω t ≤ max c 0 := by
      filter_upwards [hev, eventually_ge_atTop (0 : ℝ), hω.eventually_pos] with t ht ht0 hpos
      exact ⟨div_nonneg (hω.nonneg (mul_nonneg hKpos.le ht0)) hpos.le,
        (div_le_iff₀ hpos).mpr (ht.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) hpos.le))⟩
    refine ⟨K, hK, ⟨max c 0, eventually_map.mpr (hev_div.mono fun _ h ↦ h.2)⟩, ?_⟩
    exact (limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop (hev_div.mono fun _ h ↦ h.1))
      (hev_div.mono fun _ h ↦ h.2)).trans_lt (max_lt hcK (zero_lt_one.trans hK))

/-- `ENNReal` `limsup` characterization of `HasGrowthProp ω γ` for a weight function `ω`. -/
theorem IsWeightFun.hasGrowthProp_iff_limsup_ennreal {ω : ℝ → ℝ} (hω : IsWeightFun ω) {γ : ℝ} :
    HasGrowthProp ω γ ↔ ∃ K > 1,
      Filter.limsup (fun t ↦ ENNReal.ofReal (ω (K ^ γ * t) / ω t)) atTop < ENNReal.ofReal K := by
  rw [hω.hasGrowthProp_iff_exists_eventually_le]
  refine ⟨fun ⟨K, hK, c, hcK, hev⟩ ↦ ⟨K, hK, ?_⟩, fun ⟨K, hK, hlim⟩ ↦ ?_⟩
  · have hev' : ∀ᶠ t in atTop,
        ENNReal.ofReal (ω (K ^ γ * t) / ω t) ≤ ENNReal.ofReal (max c 0) := by
      filter_upwards [hev, hω.eventually_pos] with t ht hpos
      exact ENNReal.ofReal_le_ofReal <| (div_le_iff₀ hpos).mpr <|
        ht.trans (mul_le_mul_of_nonneg_right (le_max_left c 0) hpos.le)
    exact (limsup_le_of_le (by isBoundedDefault) hev').trans_lt <|
      (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hK)).mpr (max_lt hcK (zero_lt_one.trans hK))
  · let L := Filter.limsup (fun t ↦ ENNReal.ofReal (ω (K ^ γ * t) / ω t)) atTop
    have hL_top : L ≠ ⊤ := (hlim.trans_le le_top).ne
    have hL_lt : L.toReal < K := (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hK)).mp
      ((ENNReal.ofReal_toReal hL_top).symm ▸ hlim)
    let c : ℝ := (L.toReal + K) / 2
    have hc_pos : 0 < c := by have := ENNReal.toReal_nonneg (a := L); dsimp [c]; linarith
    have hLc : L < ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_toReal hL_top, ENNReal.ofReal_lt_ofReal_iff hc_pos]; dsimp [c]; linarith
    refine ⟨K, hK, c, by dsimp [c]; linarith, ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt hLc, hω.eventually_pos] with t ht hpos
    exact ((div_lt_iff₀ hpos).mp ((ENNReal.ofReal_lt_ofReal_iff hc_pos).mp ht)).le

/-- Downward monotonicity of `HasGrowthProp ω γ` in the exponent `γ` for a weight function `ω`. -/
theorem IsWeightFun.hasGrowthProp_mono {ω : ℝ → ℝ} (hω : IsWeightFun ω) {γ' γ : ℝ} (hγ : γ' ≤ γ)
    (h : HasGrowthProp ω γ) : HasGrowthProp ω γ' := by
  rw [hω.hasGrowthProp_iff_exists_eventually_le] at h ⊢
  rcases h with ⟨K, hK, c, hcK, hev⟩
  refine ⟨K, hK, c, hcK, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (0 : ℝ)] with t ht ht0
  exact (hω.le_of_le (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hK.le) γ') ht0)
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hK.le hγ) ht0)).trans ht

/-- Every weight function satisfies `HasGrowthProp ω γ` for all nonpositive exponents `γ ≤ 0`. -/
theorem IsWeightFun.hasGrowthProp_of_nonpos {ω : ℝ → ℝ} (hω : IsWeightFun ω) {γ : ℝ}
    (hγ : γ ≤ 0) : HasGrowthProp ω γ := by
  rw [hω.hasGrowthProp_iff_exists_eventually_le]
  refine ⟨2, one_lt_two, 1, one_lt_two, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa only [one_mul] using hω.le_of_le (mul_nonneg (Real.rpow_nonneg zero_le_two γ) ht)
    ((mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos one_le_two hγ) ht).trans_eq
      (one_mul t))

/-- Any `γ > 0` satisfying `HasGrowthProp ω γ` bounds `growthIndex ω` from below. -/
theorem ofReal_le_growthIndex {ω : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ) (h : HasGrowthProp ω γ) :
    ENNReal.ofReal γ ≤ growthIndex ω := growthIndex_def ω ▸ le_sSup ⟨γ, hγ, h, rfl⟩

/-- Upper-bound characterization of `growthIndex ω`: `growthIndex ω ≤ B` if and only if
`ENNReal.ofReal γ ≤ B` for every `γ > 0` satisfying `HasGrowthProp ω γ`. -/
theorem growthIndex_le_iff {ω : ℝ → ℝ} {B : ENNReal} :
    growthIndex ω ≤ B ↔ ∀ γ : ℝ, 0 < γ → HasGrowthProp ω γ → ENNReal.ofReal γ ≤ B := by
  rw [growthIndex_def, sSup_le_iff]
  refine ⟨fun h γ hγ hP ↦ h (ENNReal.ofReal γ) ⟨γ, hγ, hP, rfl⟩, ?_⟩
  rintro h _ ⟨γ, hγ, hP, rfl⟩; exact h γ hγ hP

/-- For a weight function `ω`, every `γ > 0` strictly below `growthIndex ω` satisfies
`HasGrowthProp ω γ`. -/
theorem IsWeightFun.hasGrowthProp_of_lt_growthIndex {ω : ℝ → ℝ} (hω : IsWeightFun ω) {γ : ℝ}
    (hγ : 0 < γ) (hlt : ENNReal.ofReal γ < growthIndex ω) : HasGrowthProp ω γ := by
  rcases lt_sSup_iff.mp (growthIndex_def ω ▸ hlt) with ⟨_, ⟨γ₁, hγ₁, hP₁, rfl⟩, hlt'⟩
  have hlt_real : γ < γ₁ := by
    simpa [ENNReal.toReal_ofReal hγ.le, ENNReal.toReal_ofReal hγ₁.le] using
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt'
  exact hω.hasGrowthProp_mono hlt_real.le hP₁

/-! ### Positivity of `γ(ω)` and condition `(ω_1)` -/

private lemma iterate_scale_bound {ω : ℝ → ℝ} {R c T₀ : ℝ} (hR : 1 ≤ R) (hc : 0 ≤ c) (hT₀ : 0 ≤ T₀)
    (hstep : ∀ t ≥ T₀, ω (R * t) ≤ c * ω t) (n : ℕ) {t : ℝ} (ht : T₀ ≤ t) :
    ω (R ^ n * t) ≤ c ^ n * ω t := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hRm : 1 ≤ R ^ m := one_le_pow₀ hR
    have hmt : T₀ ≤ R ^ m * t := by
      simpa only [one_mul] using mul_le_mul hRm ht hT₀ (zero_le_one.trans hRm)
    calc
      ω (R ^ (m + 1) * t) = ω (R * (R ^ m * t)) := by rw [pow_succ', mul_assoc]
      _ ≤ c * (c ^ m * ω t) := (hstep _ hmt).trans (mul_le_mul_of_nonneg_left ih hc)
      _ = c ^ (m + 1) * ω t := by rw [pow_succ', mul_assoc]

private lemma exists_nat_one_le_mul_pow_lt_one (M : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ n : ℕ, 1 ≤ n ∧ M * q ^ n < 1 := by
  have htend : Tendsto (fun n : ℕ ↦ M * q ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul M
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  exact ⟨max N 1, le_max_right N 1, hN (max N 1) (le_max_left N 1)⟩

private lemma rpow_log_div_log {K R : ℝ} (hK1 : 1 < K) (hR_pos : 0 < R) :
    K ^ (Real.log R / Real.log K) = R := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hK1),
    mul_div_cancel₀ _ (Real.log_pos hK1).ne', Real.exp_log hR_pos]

/-- For a weight function `ω`, the growth index `growthIndex ω` is strictly positive if and only if
`ω` satisfies condition `(ω_1)`. -/
theorem IsWeightFun.growthIndex_pos_iff_hasOmega1 {ω : ℝ → ℝ} (hω : IsWeightFun ω) :
    0 < growthIndex ω ↔ HasOmega1 ω := by
  constructor
  · intro hpos
    rcases lt_sSup_iff.mp (growthIndex_def ω ▸ hpos) with ⟨_, ⟨γ, hγ, hP, rfl⟩, -⟩
    obtain ⟨K, hK, c, _, hev⟩ := hω.hasGrowthProp_iff_exists_eventually_le.mp hP
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
    let T₁ : ℝ := max T₀ 0
    have hT₁_nn : 0 ≤ T₁ := le_max_right T₀ 0
    have hR1 : 1 < K ^ γ := Real.one_lt_rpow hK hγ
    have hstep : ∀ t ≥ T₁, ω (K ^ γ * t) ≤ max c 1 * ω t := fun t ht ↦
      (hT₀ t ((le_max_left T₀ 0).trans ht)).trans
        (mul_le_mul_of_nonneg_right (le_max_left c 1) (hω.nonneg (hT₁_nn.trans ht)))
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hR1).eventually_ge_atTop 2).exists
    refine (hasOmega1_iff ω).mpr (isBigO_iff.mpr ⟨(max c 1) ^ n, ?_⟩)
    filter_upwards [eventually_ge_atTop T₁] with t ht
    have ht0 : 0 ≤ t := hT₁_nn.trans ht
    rw [Real.norm_of_nonneg (hω.nonneg (by positivity)), Real.norm_of_nonneg (hω.nonneg ht0)]
    exact (hω.le_of_le (by positivity) (mul_le_mul_of_nonneg_right hn ht0)).trans
      (iterate_scale_bound hR1.le (zero_le_one.trans (le_max_right c 1)) hT₁_nn hstep n ht)
  · intro h1
    obtain ⟨C₀, hC₀⟩ := isBigO_iff.mp ((hasOmega1_iff ω).mp h1)
    let C : ℝ := max C₀ 1
    let K : ℝ := C + 1
    have hK1 : 1 < K := by have := le_max_right C₀ 1; dsimp [K, C]; linarith
    let γ : ℝ := Real.log 2 / Real.log K
    have hγ : 0 < γ := div_pos (Real.log_pos one_lt_two) (Real.log_pos hK1)
    have hP : HasGrowthProp ω γ := by
      rw [hω.hasGrowthProp_iff_exists_eventually_le]
      refine ⟨K, hK1, C, by dsimp [K]; linarith, ?_⟩
      filter_upwards [hC₀, eventually_ge_atTop (0 : ℝ)] with t ht ht0
      rw [Real.norm_of_nonneg (hω.nonneg (by positivity)), Real.norm_of_nonneg (hω.nonneg ht0)]
        at ht
      exact (rpow_log_div_log hK1 zero_lt_two).symm ▸
        ht.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) (hω.nonneg ht0))
    exact (ENNReal.ofReal_pos.mpr hγ).trans_le (ofReal_le_growthIndex hγ hP)

/-- Every BMT weight function has strictly positive growth index. -/
theorem IsBMTWeight.growthIndex_pos {ω : ℝ → ℝ} (hω : IsBMTWeight ω) : 0 < growthIndex ω :=
  hω.isWeightFun.growthIndex_pos_iff_hasOmega1.mpr hω.hasOmega1

/-! ### The integral transform `κ_ω` (`kappaWeight`) and strong non-quasianalyticity -/

private lemma integrableOn_inv_sq_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ 1 / u ^ 2) (Set.Ioi a) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) ha).congr_fun (fun u hu ↦ ?_)
    measurableSet_Ioi
  change u ^ (-2 : ℝ) = 1 / u ^ 2
  rw [Real.rpow_neg (ha.trans hu).le, Real.rpow_two, one_div]

private lemma integral_inv_sq_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ u : ℝ in Set.Ioi a, 1 / u ^ 2 = 1 / a := by
  have hcongr : ∫ u : ℝ in Set.Ioi a, 1 / u ^ 2 = ∫ u : ℝ in Set.Ioi a, u ^ (-2 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
      rw [Real.rpow_neg (ha.trans hu).le, Real.rpow_two, one_div]
  rw [hcongr, integral_Ioi_rpow_of_lt (by norm_num) ha, show (-2 : ℝ) + 1 = -1 by norm_num,
    Real.rpow_neg_one, one_div]
  ring

private lemma integral_inv_sq_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u : ℝ in Set.Ioc a b, 1 / u ^ 2 = 1 / a - 1 / b := by
  have hint := integrableOn_inv_sq_Ioi ha
  have hunion : Set.Ioc a b ∪ Set.Ioi b = Set.Ioi a := Set.Ioc_union_Ioi_eq_Ioi hab
  have hsplit : ∫ u : ℝ in Set.Ioi a, 1 / u ^ 2 =
      (∫ u : ℝ in Set.Ioc a b, 1 / u ^ 2) + ∫ u : ℝ in Set.Ioi b, 1 / u ^ 2 := by
    rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set (hunion ▸ Set.subset_union_left))
      (hint.mono_set (hunion ▸ Set.subset_union_right))]
  rw [integral_inv_sq_Ioi ha, integral_inv_sq_Ioi (ha.trans_le hab)] at hsplit; linarith

/-- Evaluation of `κ_ω` at `0`: `κ_ω(0) = ω(0)`. -/
theorem kappaWeight_zero (ω : ℝ → ℝ) : kappaWeight ω 0 = ω 0 := by
  rw [kappaWeight_apply, integral_Ici_eq_integral_Ioi]
  have hfun : (fun t : ℝ ↦ ω (0 * t) / t ^ 2) = fun t : ℝ ↦ ω 0 * (1 / t ^ 2) := by
    ext t; simp only [zero_mul, div_eq_mul_inv, one_mul]
  rw [hfun, integral_const_mul, integral_inv_sq_Ioi zero_lt_one, div_one, mul_one]

/-- Change-of-variables representation `κ_ω(y) = y * ∫_{y}^{+∞} ω(u) / u^2 du` for `y > 0`. -/
theorem kappaWeight_eq_mul_integral_Ioi {ω : ℝ → ℝ} {y : ℝ} (hy : 0 < y) :
    kappaWeight ω y = y * ∫ u in Set.Ioi y, ω u / u ^ 2 := by
  rw [kappaWeight_apply, integral_Ici_eq_integral_Ioi]
  have hfun : (fun t : ℝ ↦ ω (y * t) / t ^ 2) =
      fun t : ℝ ↦ y ^ 2 * ((fun u ↦ ω u / u ^ 2) (y * t)) := by ext t; field_simp [hy.ne']
  rw [hfun, integral_const_mul, integral_comp_mul_left_Ioi (fun u ↦ ω u / u ^ 2) 1 hy, mul_one,
    smul_eq_mul]
  field_simp [hy.ne']

private lemma IsWeightFun.measurable_extend {ω : ℝ → ℝ} (hω : IsWeightFun ω) :
    Measurable (fun t : ℝ ↦ if 0 ≤ t then ω t else ω 0) := by
  refine Monotone.measurable fun s t hst ↦ ?_
  split_ifs with hs ht ht
  · exact hω.le_of_le hs hst
  · exact absurd (hs.trans hst) ht
  · exact hω.le_of_le le_rfl ht
  · exact le_rfl

private lemma IsWeightFun.aestronglyMeasurable_scale_div_sq {ω : ℝ → ℝ} (hω : IsWeightFun ω)
    {y : ℝ} (hy : 0 ≤ y) {s : Set ℝ} (hs : MeasurableSet s) (hs0 : s ⊆ Set.Ici 0) :
    AEStronglyMeasurable (fun t : ℝ ↦ ω (y * t) / t ^ 2) (volume.restrict s) := by
  have hg : Measurable (fun t ↦ (if 0 ≤ y * t then ω (y * t) else ω 0) / t ^ 2) :=
    (hω.measurable_extend.comp (measurable_const.mul measurable_id')).div
      (measurable_id'.pow_const 2)
  refine hg.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem hs] with t ht using by simp [mul_nonneg hy (hs0 ht)]

private lemma IsWeightFun.integrableOn_div_sq_Ioc {ω : ℝ → ℝ} (hω : IsWeightFun ω) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) : IntegrableOn (fun u : ℝ ↦ ω u / u ^ 2) (Set.Ioc a b) := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ ω u / u ^ 2) (volume.restrict (Set.Ioc a b)) := by
    simpa [one_mul] using hω.aestronglyMeasurable_scale_div_sq zero_le_one measurableSet_Ioc
      (fun u hu ↦ ha.le.trans hu.1.le)
  refine Integrable.mono' (integrableOn_const (C := ω b / a ^ 2) measure_Ioc_lt_top.ne) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have hu_pos : 0 < u := ha.trans_le hu.1.le
  rw [Real.norm_of_nonneg (div_nonneg (hω.nonneg hu_pos.le) (sq_nonneg u))]
  exact div_le_div₀ (hω.nonneg (ha.le.trans hab)) (hω.le_of_le hu_pos.le hu.2)
    (pow_pos ha 2) (pow_le_pow_left₀ ha.le hu.1.le 2)

private lemma IsWeightFun.setIntegral_Ioc_div_sq_ge {ω : ℝ → ℝ} (hω : IsWeightFun ω) {a b c : ℝ}
    (hc : 0 ≤ c) (hca : c ≤ a) (ha : 0 < a) (hab : a ≤ b) :
    ω c * (1 / a - 1 / b) ≤ ∫ u in Set.Ioc a b, ω u / u ^ 2 := by
  rw [← integral_inv_sq_Ioc ha hab, ← integral_const_mul]
  refine setIntegral_mono_on
    ((integrableOn_inv_sq_Ioi ha).mono_set Set.Ioc_subset_Ioi_self |>.const_mul (ω c))
    (hω.integrableOn_div_sq_Ioc ha hab) measurableSet_Ioc fun u hu ↦ ?_
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (hω.le_of_le hc (hca.trans hu.1.le)) (sq_nonneg u)

private lemma IsWeightFun.setIntegral_Ioc_div_sq_le {ω : ℝ → ℝ} (hω : IsWeightFun ω) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) : ∫ u in Set.Ioc a b, ω u / u ^ 2 ≤ ω b * (1 / a - 1 / b) := by
  rw [← integral_inv_sq_Ioc ha hab, ← integral_const_mul]
  refine setIntegral_mono_on (hω.integrableOn_div_sq_Ioc ha hab)
    ((integrableOn_inv_sq_Ioi ha).mono_set Set.Ioc_subset_Ioi_self |>.const_mul (ω b))
    measurableSet_Ioc fun u hu ↦ ?_
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (hω.le_of_le (ha.trans hu.1).le hu.2) (sq_nonneg u)

private lemma IsWeightFun.integrableOn_div_sq_Ioi_iff {ω : ℝ → ℝ} (hω : IsWeightFun ω) {y : ℝ}
    (hy : 0 < y) :
    IntegrableOn (fun u : ℝ ↦ ω u / u ^ 2) (Set.Ioi y) ↔ IsNonQuasianalyticWeightFun ω := by
  rw [isNonQuasianalyticWeightFun_iff, integrableOn_Ici_iff_integrableOn_Ioi]
  rcases le_total y 1 with hy1 | h1y
  · rw [← Set.Ioc_union_Ioi_eq_Ioi hy1, integrableOn_union]
    exact and_iff_right (hω.integrableOn_div_sq_Ioc hy hy1)
  · conv_rhs => rw [← Set.Ioc_union_Ioi_eq_Ioi h1y, integrableOn_union]
    exact (and_iff_right (hω.integrableOn_div_sq_Ioc zero_lt_one h1y)).symm

private lemma IsWeightFun.integral_Ioi_split {ω : ℝ → ℝ} (hω : IsWeightFun ω)
    (hnq : IsNonQuasianalyticWeightFun ω) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in Set.Ioi a, ω u / u ^ 2 =
      (∫ u in Set.Ioc a b, ω u / u ^ 2) + ∫ u in Set.Ioi b, ω u / u ^ 2 := by
  have hint := (hω.integrableOn_div_sq_Ioi_iff ha).mpr hnq
  have hunion : Set.Ioc a b ∪ Set.Ioi b = Set.Ioi a := Set.Ioc_union_Ioi_eq_Ioi hab
  rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint.mono_set (hunion ▸ Set.subset_union_left))
    (hint.mono_set (hunion ▸ Set.subset_union_right))]

/-- For a weight function `ω` and any `y > 0`, `t ↦ ω(y * t) / t^2` is integrable on `[1, +∞)` if
and only if `ω` satisfies the non-quasianalyticity condition `(ω_nq)`. -/
theorem IsWeightFun.integrableOn_kappaWeight_iff {ω : ℝ → ℝ} (hω : IsWeightFun ω) {y : ℝ}
    (hy : 0 < y) :
    IntegrableOn (fun t ↦ ω (y * t) / t ^ 2) (Set.Ici 1) ↔ IsNonQuasianalyticWeightFun ω := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi, ← hω.integrableOn_div_sq_Ioi_iff hy]
  have hmul := integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ ω u / u ^ 2) 1 hy
  rw [mul_one] at hmul; rw [← hmul]
  exact ⟨fun h ↦ IntegrableOn.congr_fun (h.const_mul (y ^ 2)⁻¹)
      (fun _ _ ↦ by field_simp [hy.ne']) measurableSet_Ioi,
    fun h ↦ IntegrableOn.congr_fun (h.const_mul (y ^ 2))
      (fun _ _ ↦ by field_simp [hy.ne']) measurableSet_Ioi⟩

private lemma IsWeightFun.integrableOn_kappaWeight_of_nonneg {ω : ℝ → ℝ} (hω : IsWeightFun ω)
    (hnq : IsNonQuasianalyticWeightFun ω) {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn (fun t ↦ ω (y * t) / t ^ 2) (Set.Ici 1) := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hfun : (fun t : ℝ ↦ ω (0 * t) / t ^ 2) = fun t : ℝ ↦ ω 0 * (1 / t ^ 2) := by
      ext t; simp only [zero_mul, div_eq_mul_inv, one_mul]
    exact hfun ▸ (integrableOn_inv_sq_Ioi zero_lt_one).const_mul (ω 0)
  · exact (hω.integrableOn_kappaWeight_iff hy_pos).mpr hnq

/-- For a non-quasianalytic weight function `ω`, `ω y ≤ κ_ω(y)` for all `y ≥ 0`. -/
theorem IsWeightFun.le_kappaWeight {ω : ℝ → ℝ} (hω : IsWeightFun ω)
    (hnq : IsNonQuasianalyticWeightFun ω) {y : ℝ} (hy : 0 ≤ y) : ω y ≤ kappaWeight ω y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · rw [kappaWeight_zero]
  · rw [kappaWeight_eq_mul_integral_Ioi hy_pos]
    have hmono : ∫ u in Set.Ioi y, ω y * (1 / u ^ 2) ≤ ∫ u in Set.Ioi y, ω u / u ^ 2 := by
      refine setIntegral_mono_on ((integrableOn_inv_sq_Ioi hy_pos).const_mul (ω y))
        ((hω.integrableOn_div_sq_Ioi_iff hy_pos).mpr hnq) measurableSet_Ioi fun u hu ↦ ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (hω.le_of_le hy (le_of_lt hu)) (sq_nonneg u)
    rw [integral_const_mul, integral_inv_sq_Ioi hy_pos] at hmono
    exact (by field_simp [hy_pos.ne'] : ω y = y * (ω y * (1 / y))).trans_le
      (mul_le_mul_of_nonneg_left hmono hy_pos.le)

/-- For a non-quasianalytic weight function `ω`, `κ_ω` is again a weight function. -/
theorem IsWeightFun.isWeightFun_kappaWeight {ω : ℝ → ℝ} (hω : IsWeightFun ω)
    (hnq : IsNonQuasianalyticWeightFun ω) : IsWeightFun (kappaWeight ω) := by
  rw [isWeightFun_iff]
  refine ⟨fun y hy ↦ (hω.nonneg hy).trans (hω.le_kappaWeight hnq hy), ?_, ?_⟩
  · intro y₁ hy₁ y₂ hy₂ hy₁₂
    rw [kappaWeight_apply, kappaWeight_apply]
    refine setIntegral_mono_on (hω.integrableOn_kappaWeight_of_nonneg hnq hy₁)
      (hω.integrableOn_kappaWeight_of_nonneg hnq hy₂) measurableSet_Ici fun t ht ↦ ?_
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    exact div_le_div_of_nonneg_right
      (hω.le_of_le (mul_nonneg hy₁ ht0) (mul_le_mul_of_nonneg_right hy₁₂ ht0)) (sq_nonneg t)
  · refine tendsto_atTop_mono' atTop ?_ hω.tendsto_atTop
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy using hω.le_kappaWeight hnq hy

private lemma IsWeightFun.concaveOn_kappaWeight_lt {ω : ℝ → ℝ} (hω : IsWeightFun ω)
    (hnq : IsNonQuasianalyticWeightFun ω) {x z a b : ℝ} (hx : 0 ≤ x) (hxz : x < z) (ha : 0 < a)
    (hb : 0 < b) (hab : a + b = 1) :
    a * kappaWeight ω x + b * kappaWeight ω z ≤ kappaWeight ω (a * x + b * z) := by
  let y : ℝ := a * x + b * z
  have hxy : x < y := by dsimp [y]; nlinarith
  have hyz : y < z := by dsimp [y]; nlinarith
  have hy_pos : 0 < y := hx.trans_lt hxy
  have hz_pos : 0 < z := hy_pos.trans hyz
  have hsplit_y := hω.integral_Ioi_split hnq hy_pos hyz.le
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have hy_eq : y = b * z := by dsimp [y]; ring
    rw [kappaWeight_zero, kappaWeight_eq_mul_integral_Ioi hz_pos,
      kappaWeight_eq_mul_integral_Ioi hy_pos, hsplit_y]
    have hmul := mul_le_mul_of_nonneg_left
      (hω.setIntegral_Ioc_div_sq_ge le_rfl hy_pos.le hy_pos hyz.le) hy_pos.le
    have hid : y * (ω 0 * (1 / y - 1 / z)) = a * ω 0 := by
      rw [hy_eq, show a = 1 - b by linarith]; field_simp [hb.ne', hz_pos.ne']
    have hexp : y * ((∫ u in Set.Ioc y z, ω u / u ^ 2) + ∫ u in Set.Ioi z, ω u / u ^ 2) =
        y * (∫ u in Set.Ioc y z, ω u / u ^ 2) + b * (z * ∫ u in Set.Ioi z, ω u / u ^ 2) := by
      rw [hy_eq]; ring
    linarith
  · rw [kappaWeight_eq_mul_integral_Ioi hx_pos, kappaWeight_eq_mul_integral_Ioi hz_pos,
      kappaWeight_eq_mul_integral_Ioi hy_pos, hω.integral_Ioi_split hnq hx_pos hxy.le,
      show ∫ u in Set.Ioi z, ω u / u ^ 2 =
        (∫ u in Set.Ioi y, ω u / u ^ 2) - ∫ u in Set.Ioc y z, ω u / u ^ 2 by linarith]
    have hup' := mul_le_mul_of_nonneg_left (hω.setIntegral_Ioc_div_sq_le hx_pos hxy.le)
      (mul_pos ha hx_pos).le
    have hlow' := mul_le_mul_of_nonneg_left
      (hω.setIntegral_Ioc_div_sq_ge hy_pos.le le_rfl hy_pos hyz.le) (mul_pos hb hz_pos).le
    have hid_eq : a * x * (ω y * (1 / x - 1 / y)) = b * z * (ω y * (1 / y - 1 / z)) := by
      have hrel : b * (z - y) = a * (y - x) := by dsimp [y]; nlinarith
      rw [show a * x * (ω y * (1 / x - 1 / y)) = ω y * (a * (y - x)) / y by
          field_simp [hx_pos.ne', hy_pos.ne'],
        show b * z * (ω y * (1 / y - 1 / z)) = ω y * (b * (z - y)) / y by
          field_simp [hy_pos.ne', hz_pos.ne'], hrel]
    have hJ := hup'.trans (hid_eq ▸ hlow')
    have halg : y * (∫ u in Set.Ioi y, ω u / u ^ 2) -
        (a * (x * ((∫ u in Set.Ioc x y, ω u / u ^ 2) + ∫ u in Set.Ioi y, ω u / u ^ 2)) +
          b * (z * ((∫ u in Set.Ioi y, ω u / u ^ 2) - ∫ u in Set.Ioc y z, ω u / u ^ 2))) =
        b * z * (∫ u in Set.Ioc y z, ω u / u ^ 2) -
          a * x * (∫ u in Set.Ioc x y, ω u / u ^ 2) := by dsimp [y]; ring
    linarith

/-- For a non-quasianalytic weight function `ω`, `κ_ω` is concave on `[0, +∞)`. -/
theorem IsWeightFun.concaveOn_kappaWeight {ω : ℝ → ℝ} (hω : IsWeightFun ω)
    (hnq : IsNonQuasianalyticWeightFun ω) : ConcaveOn ℝ (Set.Ici 0) (kappaWeight ω) := by
  refine ⟨convex_Ici 0, fun x hx z hz a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [show b = 1 by linarith]; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [show a = 1 by linarith]; simp
  rcases lt_trichotomy x z with hxz | rfl | hzx
  · exact hω.concaveOn_kappaWeight_lt hnq hx hxz ha_pos hb_pos hab
  · rw [show a * x + b * x = x by linear_combination x * hab]
    linear_combination kappaWeight ω x * hab
  · simpa [add_comm] using hω.concaveOn_kappaWeight_lt hnq hz hzx hb_pos ha_pos (by linarith)

/-- For a non-quasianalytic weight function `ω`, `κ_ω` is subadditive on `[0, +∞)`. -/
theorem IsWeightFun.isSubadditiveWeight_kappaWeight {ω : ℝ → ℝ} (hω : IsWeightFun ω)
    (hnq : IsNonQuasianalyticWeightFun ω) : IsSubadditiveWeight (kappaWeight ω) := by
  rw [isSubadditiveWeight_iff]
  have hconc := hω.concaveOn_kappaWeight hnq
  have hf0 : 0 ≤ kappaWeight ω 0 := kappaWeight_zero ω ▸ hω.nonneg le_rfl
  intro s hs t ht
  rcases eq_or_lt_of_le (add_nonneg hs ht) with hst0 | hst_pos
  · rw [show s = 0 by linarith, show t = 0 by linarith, add_zero]; linarith
  · have h1 := hconc.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (add_nonneg hs ht) (div_nonneg ht hst_pos.le)
      (div_nonneg hs hst_pos.le) (by field_simp [hst_pos.ne']; exact add_comm t s)
    have h2 := hconc.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (add_nonneg hs ht) (div_nonneg hs hst_pos.le)
      (div_nonneg ht hst_pos.le) (by field_simp [hst_pos.ne'])
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hst_pos.ne'] at h1 h2
    have hadd := add_le_add h1 h2
    have hlhs : t / (s + t) * kappaWeight ω 0 + s / (s + t) * kappaWeight ω (s + t) +
        (s / (s + t) * kappaWeight ω 0 + t / (s + t) * kappaWeight ω (s + t)) =
        kappaWeight ω 0 + kappaWeight ω (s + t) := by field_simp [hst_pos.ne']; ring
    linarith

/-- If a non-quasianalytic weight function `ω` is continuous on `[0, +∞)`, then `κ_ω` is also
continuous on `[0, +∞)`. -/
theorem IsWeightFun.continuousOn_kappaWeight {ω : ℝ → ℝ} (hω : IsWeightFun ω)
    (hnq : IsNonQuasianalyticWeightFun ω) (hcont : ContinuousOn ω (Set.Ici 0)) :
    ContinuousOn (kappaWeight ω) (Set.Ici 0) := by
  intro y₀ hy₀
  let N : ℝ := y₀ + 1
  have hN_pos : 0 < N := by dsimp [N]; linarith [Set.mem_Ici.mp hy₀]
  have hmem : Set.Ico 0 N ∈ 𝓝[Set.Ici 0] y₀ := by
    rw [← Set.Ici_inter_Iio]; exact inter_mem_nhdsWithin _ (Iio_mem_nhds (by dsimp [N]; linarith))
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ω (N * t) / t ^ 2) ?_ ?_
    (hω.integrableOn_kappaWeight_of_nonneg hnq hN_pos.le) ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact hω.aestronglyMeasurable_scale_div_sq hy measurableSet_Ici fun _ ht ↦ zero_le_one.trans ht
  · filter_upwards [hmem] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    rw [Real.norm_of_nonneg (div_nonneg (hω.nonneg (mul_nonneg hy.1 ht0)) (sq_nonneg t))]
    exact div_le_div_of_nonneg_right
      (hω.le_of_le (mul_nonneg hy.1 ht0) (mul_le_mul_of_nonneg_right hy.2.le ht0)) (sq_nonneg t)
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have hmaps : Set.MapsTo (fun y : ℝ ↦ y * t) (Set.Ici 0) (Set.Ici 0) :=
      fun _ hy ↦ mul_nonneg hy (zero_le_one.trans ht)
    exact (ContinuousWithinAt.comp (f := fun y : ℝ ↦ y * t) (hcont (y₀ * t) (hmaps hy₀))
      (continuousWithinAt_id.mul continuousWithinAt_const) hmaps).div_const (t ^ 2)

/-- For a weight function `ω`, strong non-quasianalyticity `(ω_snq)` holds if and only if `ω` is
asymptotically equivalent to `κ_ω`. -/
theorem IsWeightFun.hasStrongNonQuasianalytic_iff_weightEquiv_kappaWeight {ω : ℝ → ℝ}
    (hω : IsWeightFun ω) : HasStrongNonQuasianalytic ω ↔ WeightEquiv ω (kappaWeight ω) := by
  refine ⟨fun hs ↦ ?_, fun heq ↦ ?_⟩
  · have hnq : IsNonQuasianalyticWeightFun ω := hs.isNonQuasianalyticWeightFun
    obtain ⟨C, _, hC⟩ := (hasStrongNonQuasianalytic_iff ω).mp hs
    rw [weightEquiv_iff, weightDominates_iff, weightDominates_iff, isBigO_iff, isBigO_iff]
    refine ⟨⟨2 * C, ?_⟩, ⟨1, ?_⟩⟩
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hω.eventually_one_le] with y hy hω1
      have hle : kappaWeight ω y ≤ C * ω y + C := kappaWeight_apply ω y ▸ (hC y hy).2
      rw [Real.norm_of_nonneg ((hω.nonneg hy.le).trans (hω.le_kappaWeight hnq hy.le)),
        Real.norm_of_nonneg (hω.nonneg hy.le)]
      nlinarith
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
      have hle := hω.le_kappaWeight hnq hy
      rw [Real.norm_of_nonneg (hω.nonneg hy),
        Real.norm_of_nonneg ((hω.nonneg hy).trans hle), one_mul]
      exact hle
  · have hnq : IsNonQuasianalyticWeightFun ω := by
      by_contra hnot
      have hzero : ∀ y > 0, kappaWeight ω y = 0 := fun y hy ↦
        kappaWeight_apply ω y ▸ integral_undef (mt (hω.integrableOn_kappaWeight_iff hy).mp hnot)
      obtain ⟨c, hc⟩ := isBigO_iff.mp ((weightDominates_iff (kappaWeight ω) ω).mp heq.2)
      have hfalse : ∀ᶠ y : ℝ in atTop, False := by
        filter_upwards [hc, eventually_gt_atTop (0 : ℝ), hω.eventually_one_le] with y hyc hy0 hω1
        rw [hzero y hy0, norm_zero, mul_zero, Real.norm_of_nonneg (hω.nonneg hy0.le)] at hyc
        linarith
      exact hfalse.exists.choose_spec
    obtain ⟨C, hC1, hC⟩ :=
      (hω.weightDominates_iff_exists_linear_bound (hω.isWeightFun_kappaWeight hnq)).mp heq.1
    exact (hasStrongNonQuasianalytic_iff ω).mpr ⟨C, zero_lt_one.trans_le hC1, fun y hy ↦
      ⟨(hω.integrableOn_kappaWeight_iff hy).mpr hnq, kappaWeight_apply ω y ▸ hC y hy.le⟩⟩

/-- Every weight function satisfying `(ω_snq)` is asymptotically equivalent to a subadditive weight
function, namely `κ_ω`. -/
theorem IsWeightFun.exists_equiv_subadditive_of_hasStrongNonQuasianalytic {ω : ℝ → ℝ}
    (hω : IsWeightFun ω) (h : HasStrongNonQuasianalytic ω) :
    ∃ σ : ℝ → ℝ, IsWeightFun σ ∧ IsSubadditiveWeight σ ∧ WeightEquiv ω σ :=
  ⟨kappaWeight ω, hω.isWeightFun_kappaWeight h.isNonQuasianalyticWeightFun,
    hω.isSubadditiveWeight_kappaWeight h.isNonQuasianalyticWeightFun,
    hω.hasStrongNonQuasianalytic_iff_weightEquiv_kappaWeight.mp h⟩

/-! ### Characterization `1 < γ(ω) ↔ (ω_snq)` -/

private lemma integrable_and_bound_of_growth {ω : ℝ → ℝ} (hω : IsWeightFun ω) {R c₁ T₀ : ℝ}
    (hR1 : 1 < R) (hc₁_pos : 0 < c₁) (hcR : c₁ < R) (hT₀ : 1 ≤ T₀)
    (hstep : ∀ z ≥ T₀, ω (R * z) ≤ c₁ * ω z) {y : ℝ} (hy : T₀ ≤ y) :
    IntegrableOn (fun t ↦ ω (y * t) / t ^ 2) (Set.Ici 1) ∧
      ∫ t in Set.Ici 1, ω (y * t) / t ^ 2 ≤ (c₁ * R / (1 - c₁ / R)) * ω y := by
  have hR_pos : 0 < R := zero_lt_one.trans hR1
  have hy_pos : 0 < y := zero_lt_one.trans_le (hT₀.trans hy)
  let s : ℕ → Set ℝ := fun n ↦ Set.Ico (R ^ n) (R ^ (n + 1))
  have hs_mono : Monotone (fun n : ℕ ↦ R ^ n) := pow_right_mono₀ hR1.le
  have hs_union : (⋃ n : ℕ, s n) = Set.Ici 1 := by
    refine (iUnion_Ico_map_succ_eq_Ici (f := fun n : ℕ ↦ R ^ n)
      (fun n ↦ by simpa using one_le_pow₀ hR1.le) fun ⟨B, hB⟩ ↦ ?_).trans (by simp)
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hR1).eventually_gt_atTop B).exists
    exact hn.not_ge (hB ⟨n, rfl⟩)
  have hpt : ∀ n : ℕ, ∀ t ∈ s n,
      0 ≤ ω (y * t) / t ^ 2 ∧ ω (y * t) / t ^ 2 ≤ c₁ ^ (n + 1) * ω y / (R ^ n) ^ 2 := by
    intro n t ht
    have ht_pos : 0 < t := (pow_pos hR_pos n).trans_le ht.1
    have hiter : ω (y * R ^ (n + 1)) ≤ c₁ ^ (n + 1) * ω y := mul_comm y (R ^ (n + 1)) ▸
      iterate_scale_bound hR1.le hc₁_pos.le (zero_le_one.trans hT₀) hstep (n + 1) hy
    exact ⟨div_nonneg (hω.nonneg (mul_nonneg hy_pos.le ht_pos.le)) (sq_nonneg t),
      div_le_div₀ (mul_nonneg (pow_nonneg hc₁_pos.le _) (hω.nonneg hy_pos.le))
        ((hω.le_of_le (mul_nonneg hy_pos.le ht_pos.le)
          (mul_le_mul_of_nonneg_left ht.2.le hy_pos.le)).trans hiter)
        (pow_pos (pow_pos hR_pos n) 2) (pow_le_pow_left₀ (pow_pos hR_pos n).le ht.1 2)⟩
  have hint_s : ∀ n : ℕ, IntegrableOn (fun t ↦ ω (y * t) / t ^ 2) (s n) := fun n ↦ by
    refine Integrable.mono'
      (integrableOn_const (C := c₁ ^ (n + 1) * ω y / (R ^ n) ^ 2) measure_Ico_lt_top.ne)
      (hω.aestronglyMeasurable_scale_div_sq hy_pos.le measurableSet_Ico
        fun t ht ↦ (pow_pos hR_pos n).le.trans ht.1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    rw [Real.norm_of_nonneg (hpt n t ht).1]; exact (hpt n t ht).2
  have hnorm_eq : ∀ n : ℕ, ∫ t in s n, ‖ω (y * t) / t ^ 2‖ = ∫ t in s n, ω (y * t) / t ^ 2 :=
    fun n ↦ setIntegral_congr_fun measurableSet_Ico fun t ht ↦ Real.norm_of_nonneg (hpt n t ht).1
  have hbound_s : ∀ n : ℕ, ∫ t in s n, ω (y * t) / t ^ 2 ≤ (c₁ * R * ω y) * (c₁ / R) ^ n := by
    intro n
    have hle_const := setIntegral_mono_on (hint_s n) (integrableOn_const measure_Ico_lt_top.ne)
      measurableSet_Ico fun t ht ↦ (hpt n t ht).2
    rw [setIntegral_const, Real.volume_real_Ico_of_le (hs_mono (Nat.le_succ n)), smul_eq_mul]
      at hle_const
    have hprod : (R ^ (n + 1) - R ^ n) * (c₁ ^ (n + 1) * ω y / (R ^ n) ^ 2) ≤
        R ^ (n + 1) * (c₁ ^ (n + 1) * ω y / (R ^ n) ^ 2) :=
      mul_le_mul_of_nonneg_right (sub_le_self _ (pow_nonneg hR_pos.le n))
        (div_nonneg (mul_nonneg (pow_nonneg hc₁_pos.le (n + 1)) (hω.nonneg hy_pos.le))
          (sq_nonneg (R ^ n)))
    have halg : R ^ (n + 1) * (c₁ ^ (n + 1) * ω y / (R ^ n) ^ 2) =
        (c₁ * R * ω y) * (c₁ / R) ^ n := by
      rw [div_pow, pow_succ, pow_succ]; field_simp [hR_pos.ne', (pow_pos hR_pos n).ne']
    exact hle_const.trans (halg ▸ hprod)
  have hq_nn : 0 ≤ c₁ / R := div_nonneg hc₁_pos.le hR_pos.le
  have hq_lt : c₁ / R < 1 := (div_lt_one hR_pos).mpr hcR
  have hgeom := (summable_geometric_of_lt_one hq_nn hq_lt).mul_left (c₁ * R * ω y)
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ t in s n, ‖ω (y * t) / t ^ 2‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ (hnorm_eq n).le.trans (hbound_s n)) hgeom
  have hint : IntegrableOn (fun t ↦ ω (y * t) / t ^ 2) (Set.Ici 1) :=
    hs_union ▸ integrableOn_iUnion_of_summable_integral_norm hint_s hsum_norm
  have hs_disj : Pairwise (Disjoint on s) := hs_mono.pairwise_disjoint_on_Ico_succ
  refine ⟨hint, ?_⟩
  rw [← hs_union, integral_iUnion (fun _ ↦ measurableSet_Ico) hs_disj (hs_union.symm ▸ hint)]
  have htsum_le := (hsum_norm.congr hnorm_eq).tsum_le_tsum hbound_s hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt] at htsum_le
  exact htsum_le.trans_eq (by ring)

/-- For a weight function `ω`, `1 < growthIndex ω` holds if and only if `ω` satisfies the strong
non-quasianalyticity condition `(ω_snq)`. -/
theorem IsWeightFun.one_lt_growthIndex_iff_hasStrongNonQuasianalytic {ω : ℝ → ℝ}
    (hω : IsWeightFun ω) : 1 < growthIndex ω ↔ HasStrongNonQuasianalytic ω := by
  refine ⟨fun hlt ↦ ?_, fun hs ↦ ?_⟩
  · rcases lt_sSup_iff.mp (growthIndex_def ω ▸ hlt) with ⟨_, ⟨γ, hγ_pos, hP, rfl⟩, h1lt⟩
    have hγ1 : 1 < γ := (ENNReal.ofReal_lt_ofReal_iff hγ_pos).mp (ENNReal.ofReal_one.symm ▸ h1lt)
    obtain ⟨K, hK1, c, hcK, hev⟩ := hω.hasGrowthProp_iff_exists_eventually_le.mp hP
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
    let T₁ : ℝ := max T₀ 1
    have hT₁ : 1 ≤ T₁ := le_max_right T₀ 1
    let c₁ : ℝ := max c 1
    have hc₁_pos : 0 < c₁ := zero_lt_one.trans_le (le_max_right c 1)
    let R : ℝ := K ^ γ
    have hKR : K < R := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hK1 hγ1
    have hR1 : 1 < R := hK1.trans hKR
    have hcR : c₁ < R := (max_lt hcK hK1).trans hKR
    have hstep : ∀ z ≥ T₁, ω (R * z) ≤ c₁ * ω z := fun z hz ↦
      (hT₀ z ((le_max_left T₀ 1).trans hz)).trans (mul_le_mul_of_nonneg_right (le_max_left c 1)
        (hω.nonneg (zero_le_one.trans (hT₁.trans hz))))
    have hT₁_int := integrable_and_bound_of_growth hω hR1 hc₁_pos hcR hT₁ hstep le_rfl
    have hnq := (hω.integrableOn_kappaWeight_iff (zero_lt_one.trans_le hT₁)).mp hT₁_int.1
    let C₀ : ℝ := c₁ * R / (1 - c₁ / R)
    have hC₀_pos : 0 < C₀ := by
      have hq : c₁ / R < 1 := (div_lt_one (zero_lt_one.trans hR1)).mpr hcR
      exact div_pos (mul_pos hc₁_pos (zero_lt_one.trans hR1)) (by linarith)
    let C : ℝ := max C₀ (C₀ * ω T₁)
    have hC_pos : 0 < C := hC₀_pos.trans_le (le_max_left _ _)
    refine (hasStrongNonQuasianalytic_iff ω).mpr
      ⟨C, hC_pos, fun y hy ↦ ⟨(hω.integrableOn_kappaWeight_iff hy).mpr hnq, ?_⟩⟩
    rcases le_total T₁ y with hy_ge | hy_le
    · have hbd := (integrable_and_bound_of_growth hω hR1 hc₁_pos hcR hT₁ hstep hy_ge).2
      have h1 := mul_le_mul_of_nonneg_right (le_max_left C₀ (C₀ * ω T₁)) (hω.nonneg hy.le)
      linarith
    · have hmono := (hω.isWeightFun_kappaWeight hnq).le_of_le hy.le hy_le
      rw [kappaWeight_apply, kappaWeight_apply] at hmono
      have hbd := hmono.trans hT₁_int.2
      have h2 : C₀ * ω T₁ ≤ C := le_max_right _ _
      have h3 : 0 ≤ C * ω y := mul_nonneg hC_pos.le (hω.nonneg hy.le)
      linarith
  · have hnq : IsNonQuasianalyticWeightFun ω := hs.isNonQuasianalyticWeightFun
    obtain ⟨C, hC_pos, hC⟩ := (hasStrongNonQuasianalytic_iff ω).mp hs
    obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hω.eventually_one_le
    let y₀ : ℝ := max Y₀ 1
    have hy₀1 : 1 ≤ y₀ := le_max_right Y₀ 1
    let A : ℝ := 2 * C + 2
    have hA2 : 2 ≤ A := by dsimp [A]; linarith
    let g : ℝ → ℝ := fun y ↦ ∫ u in Set.Ioi y, ω u / u ^ 2
    have hg_bounds : ∀ y ≥ y₀, ω y / y ≤ g y ∧ g y ≤ A * (ω y / y) := fun y hy ↦ by
      have hy_pos : 0 < y := zero_lt_one.trans_le (hy₀1.trans hy)
      have hω1 : 1 ≤ ω y := hY₀ y ((le_max_left Y₀ 1).trans hy)
      rw [show g y = kappaWeight ω y / y by
        rw [kappaWeight_eq_mul_integral_Ioi hy_pos, mul_div_cancel_left₀ _ hy_pos.ne']]
      refine ⟨div_le_div_of_nonneg_right (hω.le_kappaWeight hnq hy_pos.le) hy_pos.le, ?_⟩
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hy_pos, kappaWeight_apply]
      have hbd := (hC y hy_pos).2; dsimp [A]; nlinarith
    let θ : ℝ := 1 - 1 / (2 * A)
    have hθ_pos : 0 < θ := by
      have : 1 / (2 * A) < 1 := (div_lt_one (by linarith)).mpr (by linarith); dsimp [θ]; linarith
    have hθ_lt : θ < 1 := by
      have : 0 < 1 / (2 * A) := div_pos zero_lt_one (by linarith); dsimp [θ]; linarith
    have hg_step : ∀ y ≥ y₀, g (2 * y) ≤ θ * g y := fun y hy ↦ by
      have hy_pos : 0 < y := zero_lt_one.trans_le (hy₀1.trans hy)
      have hsplit : g y = (∫ u in Set.Ioc y (2 * y), ω u / u ^ 2) + g (2 * y) :=
        hω.integral_Ioi_split hnq hy_pos (by linarith)
      have hIoc := hω.setIntegral_Ioc_div_sq_ge hy_pos.le le_rfl hy_pos (by linarith : y ≤ 2 * y)
      have hdivA : g y / (2 * A) ≤ ω y * (1 / y - 1 / (2 * y)) := by
        rw [div_le_iff₀ (by linarith : 0 < 2 * A)]
        have hrw : ω y * (1 / y - 1 / (2 * y)) * (2 * A) = A * (ω y / y) := by
          field_simp [hy_pos.ne']; ring
        exact hrw ▸ (hg_bounds y hy).2
      have hθ_eq : g y - g y / (2 * A) = θ * g y := by dsimp [θ]; ring
      linarith
    obtain ⟨n, hn1, hnA⟩ := exists_nat_one_le_mul_pow_lt_one A hθ_pos.le hθ_lt
    let R : ℝ := (2 : ℝ) ^ n
    have hR1 : 1 < R := one_lt_pow₀ one_lt_two (Nat.one_le_iff_ne_zero.mp hn1)
    let c : ℝ := A * θ ^ n * R
    have hmax_lt : max c 1 < R :=
      max_lt (by have := zero_lt_one.trans hR1; dsimp [c]; nlinarith) hR1
    let K : ℝ := (max c 1 + R) / 2
    have hK1 : 1 < K := by have := le_max_right c 1; dsimp [K]; linarith
    let γ : ℝ := Real.log R / Real.log K
    have hγ1 : 1 < γ :=
      (one_lt_div (Real.log_pos hK1)).mpr (Real.log_lt_log (zero_lt_one.trans hK1)
        (by dsimp [K]; linarith))
    have hP : HasGrowthProp ω γ := by
      rw [hω.hasGrowthProp_iff_exists_eventually_le]
      refine ⟨K, hK1, c, by have := le_max_left c 1; dsimp [K]; linarith, ?_⟩
      filter_upwards [eventually_ge_atTop y₀] with y hy
      have hy_pos : 0 < y := zero_lt_one.trans_le (hy₀1.trans hy)
      have hiter := iterate_scale_bound one_le_two hθ_pos.le (zero_le_one.trans hy₀1) hg_step n hy
      have hdiv : ω (R * y) / (R * y) ≤ θ ^ n * (A * (ω y / y)) :=
        (hg_bounds (R * y) (by have := hR1.le; nlinarith)).1.trans <|
          hiter.trans (mul_le_mul_of_nonneg_left (hg_bounds y hy).2 (pow_nonneg hθ_pos.le n))
      rw [div_le_iff₀ (mul_pos (zero_lt_one.trans hR1) hy_pos)] at hdiv
      rw [rpow_log_div_log hK1 (zero_lt_one.trans hR1)]
      exact hdiv.trans_eq (by dsimp [c]; field_simp [hy_pos.ne'])
    have h1_lt : (1 : ENNReal) < ENNReal.ofReal γ := by
      rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hγ1)]
    exact h1_lt.trans_le (ofReal_le_growthIndex (zero_lt_one.trans hγ1) hP)

/-! ### Power substitutions `ω^{1/s}` (`rpowWeight`) and equivalence invariance -/

/-- For any weight function `ω` and `s > 0`, `rpowWeight ω s` (`t ↦ ω(t^{1/s})`) is a weight
function. -/
theorem IsWeightFun.rpowWeight {ω : ℝ → ℝ} (hω : IsWeightFun ω) {s : ℝ} (hs : 0 < s) :
    IsWeightFun (Ultradifferentiable.rpowWeight ω s) := by
  have hs_inv : 0 < 1 / s := one_div_pos.mpr hs
  refine (isWeightFun_iff _).mpr ⟨fun t ht ↦ ?_, fun t₁ ht₁ t₂ _ ht₁₂ ↦ ?_, ?_⟩
  · rw [rpowWeight_apply]; exact hω.nonneg (Real.rpow_nonneg ht _)
  · rw [rpowWeight_apply, rpowWeight_apply]
    exact hω.le_of_le (Real.rpow_nonneg ht₁ _) (Real.rpow_le_rpow ht₁ ht₁₂ hs_inv.le)
  · exact (funext (rpowWeight_apply ω s)).symm ▸ hω.tendsto_atTop.comp (tendsto_rpow_atTop hs_inv)

/-- Normalization on `[0, 1]` is preserved under `rpowWeight ω s` for `s > 0`. -/
theorem IsNormalizedWeightFun.rpowWeight {ω : ℝ → ℝ} (hω : IsNormalizedWeightFun ω) {s : ℝ}
    (hs : 0 < s) : IsNormalizedWeightFun (Ultradifferentiable.rpowWeight ω s) := by
  rw [isNormalizedWeightFun_iff] at hω ⊢
  intro t ht; rw [rpowWeight_apply]
  exact hω _ ⟨Real.rpow_nonneg ht.1 _, Real.rpow_le_one ht.1 ht.2 (one_div_pos.mpr hs).le⟩

/-- Scaling equivalence for `(P_{ω, γ})` under `rpowWeight ω s` for `s > 0`. -/
theorem IsWeightFun.hasGrowthProp_rpowWeight_iff {ω : ℝ → ℝ} (hω : IsWeightFun ω) {s : ℝ}
    (hs : 0 < s) {γ : ℝ} :
    HasGrowthProp (Ultradifferentiable.rpowWeight ω s) γ ↔ HasGrowthProp ω (γ / s) := by
  rw [(hω.rpowWeight hs).hasGrowthProp_iff_exists_eventually_le,
    hω.hasGrowthProp_iff_exists_eventually_le]
  refine ⟨fun ⟨K, hK, c, hcK, hev⟩ ↦ ⟨K, hK, c, hcK, ?_⟩,
    fun ⟨K, hK, c, hcK, hev⟩ ↦ ⟨K, hK, c, hcK, ?_⟩⟩
  · filter_upwards [(tendsto_rpow_atTop hs).eventually hev, eventually_ge_atTop (0 : ℝ)]
      with u hu hu0
    rwa [rpowWeight_apply, rpowWeight_apply,
      Real.mul_rpow (Real.rpow_nonneg (zero_le_one.trans hK.le) γ) (Real.rpow_nonneg hu0 s),
      ← Real.rpow_mul (zero_le_one.trans hK.le), mul_one_div, ← Real.rpow_mul hu0,
      mul_one_div_cancel hs.ne', Real.rpow_one] at hu
  · filter_upwards [(tendsto_rpow_atTop (one_div_pos.mpr hs)).eventually hev,
      eventually_ge_atTop (0 : ℝ)] with t ht ht0
    rwa [rpowWeight_apply, rpowWeight_apply,
      Real.mul_rpow (Real.rpow_nonneg (zero_le_one.trans hK.le) γ) ht0,
      ← Real.rpow_mul (zero_le_one.trans hK.le), mul_one_div]

/-- Power-substitution scaling formula `γ(ω^{1/s}) = s * γ(ω)` for a weight function `ω` and
`s > 0`. -/
theorem IsWeightFun.growthIndex_rpowWeight {ω : ℝ → ℝ} (hω : IsWeightFun ω) {s : ℝ} (hs : 0 < s) :
    growthIndex (Ultradifferentiable.rpowWeight ω s) = ENNReal.ofReal s * growthIndex ω := by
  apply le_antisymm
  · rw [growthIndex_le_iff]
    intro γ hγ hP
    have hle := mul_le_mul_left (ofReal_le_growthIndex (div_pos hγ hs)
      ((hω.hasGrowthProp_rpowWeight_iff hs).mp hP)) (ENNReal.ofReal s)
    rwa [← ENNReal.ofReal_mul (div_nonneg hγ.le hs.le), div_mul_cancel₀ γ hs.ne',
      mul_comm (growthIndex ω)] at hle
  · rw [growthIndex_def (ω := ω), ENNReal.mul_sSup]
    refine iSup₂_le ?_; rintro _ ⟨γ, hγ, hP, rfl⟩
    rw [← ENNReal.ofReal_mul hs.le]
    exact ofReal_le_growthIndex (mul_pos hs hγ)
      ((hω.hasGrowthProp_rpowWeight_iff hs).mpr (by rwa [mul_div_cancel_left₀ γ hs.ne']))

/-- For any BMT weight function `ω` and `s > 0`, `rpowWeight ω s` is again a BMT weight function. -/
theorem IsBMTWeight.rpowWeight {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {s : ℝ} (hs : 0 < s) :
    IsBMTWeight (Ultradifferentiable.rpowWeight ω s) := by
  have hs_inv : 0 < 1 / s := one_div_pos.mpr hs
  have hwt : IsWeightFun (Ultradifferentiable.rpowWeight ω s) := hω.isWeightFun.rpowWeight hs
  refine (isBMTWeight_iff _).mpr ⟨hwt, ?_, ?_, ?_, ?_, ?_⟩
  · exact (funext (rpowWeight_apply ω s)).symm ▸
      hω.continuousOn.comp (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hs_inv.le)
        fun t ht ↦ Real.rpow_nonneg ht _
  · rw [rpowWeight_apply, Real.zero_rpow hs_inv.ne', hω.map_zero]
  · rw [← hwt.growthIndex_pos_iff_hasOmega1, hω.isWeightFun.growthIndex_rpowWeight hs]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hs).ne' hω.growthIndex_pos.ne'
  · rw [hasOmega3_iff]
    refine ((((hasOmega3_iff ω).mp hω.hasOmega3).comp_tendsto
      (tendsto_rpow_atTop hs_inv)).const_mul_left s).congr' ?_
      (Eventually.of_forall fun t ↦ (rpowWeight_apply ω s t).symm)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [Function.comp_apply]
    rw [Real.log_rpow ht, ← mul_assoc, mul_one_div_cancel hs.ne', one_mul]
  · rw [hasOmega4_iff]
    refine (((hasOmega4_iff ω).mp hω.hasOmega4).comp_linearMap
      (LinearMap.lsmul ℝ ℝ (1 / s))).congr fun t _ ↦ ?_
    simp only [Function.comp_apply, LinearMap.lsmul_apply, smul_eq_mul, rpowWeight_apply]
    rw [← Real.exp_mul, mul_comm]

private lemma hasGrowthProp_of_weightEquiv_aux {σ τ : ℝ → ℝ} (hσ : IsWeightFun σ)
    (hτ : IsWeightFun τ) (heq : WeightEquiv σ τ) {γ : ℝ} (hγ : 0 < γ) (hP : HasGrowthProp σ γ) :
    HasGrowthProp τ γ := by
  obtain ⟨K, hK1, c, hcK, hev⟩ := hσ.hasGrowthProp_iff_exists_eventually_le.mp hP
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
  let c₁ : ℝ := max c 1
  have hc₁1 : 1 ≤ c₁ := le_max_right c 1
  have hK_pos : 0 < K := zero_lt_one.trans hK1
  let R : ℝ := K ^ γ
  have hR1 : 1 < R := Real.one_lt_rpow hK1 hγ
  obtain ⟨A₁, hA₁⟩ := isBigO_iff.mp ((weightDominates_iff σ τ).mp heq.1)
  obtain ⟨A₂, hA₂⟩ := isBigO_iff.mp ((weightDominates_iff τ σ).mp heq.2)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hA₁.and (hA₂.and (eventually_ge_atTop (max T₀ 1))))
  let A : ℝ := max (max A₁ A₂) 1
  have hA_pos : 0 < A := zero_lt_one.trans_le (le_max_right _ _)
  have hstep : ∀ t ≥ max T₀ 1, σ (R * t) ≤ c₁ * σ t := fun t ht ↦
    (hT₀ t ((le_max_left T₀ 1).trans ht)).trans (mul_le_mul_of_nonneg_right (le_max_left c 1)
      (hσ.nonneg (zero_le_one.trans ((le_max_right T₀ 1).trans ht))))
  obtain ⟨n, hn1, hnA⟩ := exists_nat_one_le_mul_pow_lt_one (A ^ 2)
    (div_nonneg (zero_le_one.trans hc₁1) hK_pos.le) ((div_lt_one hK_pos).mpr (max_lt hcK hK1))
  let K' : ℝ := K ^ n
  let c' : ℝ := A ^ 2 * c₁ ^ n
  have hK'γ : K' ^ γ = R ^ n := by
    dsimp [K', R]
    rw [← Real.rpow_natCast K n, ← Real.rpow_mul hK_pos.le, mul_comm (n : ℝ) γ,
      Real.rpow_mul hK_pos.le, Real.rpow_natCast]
  rw [hτ.hasGrowthProp_iff_exists_eventually_le]
  refine ⟨K', one_lt_pow₀ hK1 (Nat.one_le_iff_ne_zero.mp hn1), c',
    by rwa [div_pow, mul_div_assoc', div_lt_one (pow_pos hK_pos n)] at hnA, ?_⟩
  filter_upwards [eventually_ge_atTop (max T₁ (max T₀ 1))] with t ht
  have htT₁ : T₁ ≤ t := (le_max_left T₁ _).trans ht
  have htT₀ : max T₀ 1 ≤ t := (le_max_right T₁ _).trans ht
  have ht0 : 0 ≤ t := zero_le_one.trans ((le_max_right T₀ 1).trans htT₀)
  have hRn1 : 1 ≤ R ^ n := one_le_pow₀ hR1.le
  have hRnt_nn : 0 ≤ R ^ n * t := mul_nonneg (zero_le_one.trans hRn1) ht0
  obtain ⟨hτ_le_σ, -⟩ := hT₁ (R ^ n * t) (by have := (le_max_right T₀ 1).trans htT₀; nlinarith)
  obtain ⟨-, hσ_le_τ, -⟩ := hT₁ t htT₁
  rw [Real.norm_of_nonneg (hτ.nonneg hRnt_nn), Real.norm_of_nonneg (hσ.nonneg hRnt_nn)] at hτ_le_σ
  rw [Real.norm_of_nonneg (hσ.nonneg ht0), Real.norm_of_nonneg (hτ.nonneg ht0)] at hσ_le_τ
  have hτ_A : τ (R ^ n * t) ≤ A * σ (R ^ n * t) := hτ_le_σ.trans
    (mul_le_mul_of_nonneg_right ((le_max_left A₁ A₂).trans (le_max_left _ _)) (hσ.nonneg hRnt_nn))
  have hσ_A : σ t ≤ A * τ t := hσ_le_τ.trans
    (mul_le_mul_of_nonneg_right ((le_max_right A₁ A₂).trans (le_max_left _ _)) (hτ.nonneg ht0))
  have hσ_iter := iterate_scale_bound hR1.le (zero_le_one.trans hc₁1)
    (zero_le_one.trans (le_max_right T₀ 1)) hstep n htT₀
  rw [hK'γ]
  calc
    τ (R ^ n * t) ≤ A * (c₁ ^ n * σ t) := hτ_A.trans (mul_le_mul_of_nonneg_left hσ_iter hA_pos.le)
    _ ≤ A * (c₁ ^ n * (A * τ t)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hσ_A (pow_nonneg (zero_le_one.trans hc₁1) n)) hA_pos.le
    _ = c' * τ t := by dsimp [c']; ring

/-- For asymptotically equivalent weight functions `σ` and `τ` and any `γ > 0`, `HasGrowthProp σ γ`
holds if and only if `HasGrowthProp τ γ` holds. -/
theorem IsWeightFun.hasGrowthProp_iff_of_weightEquiv {σ τ : ℝ → ℝ} (hσ : IsWeightFun σ)
    (hτ : IsWeightFun τ) (heq : WeightEquiv σ τ) {γ : ℝ} (hγ : 0 < γ) :
    HasGrowthProp σ γ ↔ HasGrowthProp τ γ :=
  ⟨hasGrowthProp_of_weightEquiv_aux hσ hτ heq hγ,
    hasGrowthProp_of_weightEquiv_aux hτ hσ heq.symm hγ⟩

/-- Invariance of the growth index under asymptotic equivalence of weight functions. -/
theorem WeightEquiv.growthIndex_eq {σ τ : ℝ → ℝ} (hσ : IsWeightFun σ) (hτ : IsWeightFun τ)
    (heq : WeightEquiv σ τ) : growthIndex σ = growthIndex τ := by
  rw [growthIndex_def, growthIndex_def]
  congr 1; ext x
  exact ⟨fun ⟨γ, hγ, hP, hx⟩ ↦ ⟨γ, hγ, (hσ.hasGrowthProp_iff_of_weightEquiv hτ heq hγ).mp hP, hx⟩,
    fun ⟨γ, hγ, hP, hx⟩ ↦ ⟨γ, hγ, (hσ.hasGrowthProp_iff_of_weightEquiv hτ heq hγ).mpr hP, hx⟩⟩

/-! ### Quasianalyticity, non-quasianalyticity, and `(ω_5)` / `(ω_2)` -/

/-- Every quasianalytic weight function `ω` satisfies `growthIndex ω ≤ 1`. -/
theorem IsWeightFun.growthIndex_le_one_of_isQuasianalyticWeightFun {ω : ℝ → ℝ}
    (hω : IsWeightFun ω) (hqa : IsQuasianalyticWeightFun ω) : growthIndex ω ≤ 1 := by
  by_contra! hgt
  exact (isQuasianalyticWeightFun_iff ω).mp hqa
    (hω.one_lt_growthIndex_iff_hasStrongNonQuasianalytic.mp hgt).isNonQuasianalyticWeightFun

/-- Every non-quasianalytic weight function `ω` satisfies condition `(ω_5)` (`ω(t) = o(t)`). -/
theorem IsWeightFun.hasOmega5_of_isNonQuasianalyticWeightFun {ω : ℝ → ℝ} (hω : IsWeightFun ω)
    (hnq : IsNonQuasianalyticWeightFun ω) : HasOmega5 ω := by
  rw [hasOmega5_iff, isLittleO_iff_tendsto']
  · have htend_tail : Tendsto (fun t : ℝ ↦ ∫ u in Set.Ioi t, ω u / u ^ 2) atTop (𝓝 0) := by
      have hcongr : (fun t : ℝ ↦ ∫ u in Set.Ioi t, ω u / u ^ 2) =ᶠ[atTop]
          fun t : ℝ ↦ ∫ u in Set.Ici 1, (Set.Ioi t).indicator (fun u ↦ ω u / u ^ 2) u := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
          Set.inter_eq_self_of_subset_left
            (Set.Ioi_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht))]
      refine Tendsto.congr' hcongr.symm ?_
      rw [show (0 : ℝ) = ∫ _ in Set.Ici (1 : ℝ), (0 : ℝ) by simp]
      have hmeas_base : AEStronglyMeasurable (fun u : ℝ ↦ ω u / u ^ 2)
          (volume.restrict (Set.Ici 1)) := by
        simpa [one_mul] using hω.aestronglyMeasurable_scale_div_sq zero_le_one measurableSet_Ici
          (fun _ hu ↦ zero_le_one.trans hu)
      refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ ω u / u ^ 2)
        (Eventually.of_forall fun _ ↦ hmeas_base.indicator measurableSet_Ioi) ?_
        ((isNonQuasianalyticWeightFun_iff ω).mp hnq) ?_
      · refine Eventually.of_forall fun t ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
        have hωu : 0 ≤ ω u := hω.nonneg (zero_le_one.trans hu)
        by_cases hut : u ∈ Set.Ioi t <;> simp [hut, abs_of_nonneg hωu, div_nonneg hωu (sq_nonneg u)]
      · filter_upwards [ae_restrict_mem measurableSet_Ici] with u _
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop u] with t htu using by simp [not_lt.mpr htu]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_tail ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      exact div_nonneg (hω.nonneg (zero_le_one.trans ht)) (zero_le_one.trans ht)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := zero_lt_one.trans_le ht
      have hκ := (kappaWeight_eq_mul_integral_Ioi ht_pos).symm ▸ hω.le_kappaWeight hnq ht_pos.le
      simpa only [id_eq, div_le_iff₀ ht_pos, mul_comm] using hκ
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht h0 using absurd h0 ht.ne'

/-- Every non-quasianalytic weight function `ω` satisfies condition `(ω_2)` (`ω(t) = O(t)`). -/
theorem IsWeightFun.hasOmega2_of_isNonQuasianalyticWeightFun {ω : ℝ → ℝ} (hω : IsWeightFun ω)
    (hnq : IsNonQuasianalyticWeightFun ω) : HasOmega2 ω :=
  (hω.hasOmega5_of_isNonQuasianalyticWeightFun hnq).hasOmega2

end

end Ultradifferentiable

end Papers.arxiv_2401_10933

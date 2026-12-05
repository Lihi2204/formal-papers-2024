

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

public import Papers.arxiv_2401_10933.GrowthIndex
public import Papers.arxiv_2401_10933.AssociatedWeight

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Almost Subadditive Weight Functions, Growth Index Bounds, and Power Substitutions

Equivalence invariance and normalization of weight functions, sharp lower bounds on `γ(ω)` under
almost subadditivity and generalized almost subadditivity, criticality of `q₀ = 1 / 2` and `(ω_1)`
converses, uncountable pairwise non-equivalent families `ω^{1/a}` without almost subadditive
equivalents, and Gevrey / logarithmic-power benchmark weights.

## Main definitions

* `Ultradifferentiable.gevreyWeight`: the Gevrey weight `ω_s(t) = (max t 0)^{1/s}`.
* `Ultradifferentiable.logPowerWeight`: the logarithmic-power weight `σ_s(t) = (max 0 (log t))^s`.
* `Ultradifferentiable.genAbaninInterval`: generalized parameter interval `ℐ_{q₀, ω}`.

## Main results

* Equivalence invariance (`WeightEquiv.hasOmega1_iff`, `WeightEquiv.hasOmega2_iff`,
  `WeightEquiv.hasOmega3_iff`, `WeightEquiv.hasOmega5_iff`,
  `WeightEquiv.isNonQuasianalyticWeightFun_iff`, `WeightEquiv.isQuasianalyticWeightFun_iff`,
  `WeightEquiv.hasStrongNonQuasianalytic_iff`) and normalization
  (`IsWeightFun.exists_isNormalizedWeightFun_weightEquiv`,
  `IsBMTWeight.exists_isNormalizedWeightFun_weightEquiv`).
* Growth-index bounds (`log_two_div_log_two_add_log_pos`, `log_two_div_log_two_add_log_eq`,
  `IsWeightFun.ofReal_le_growthIndex_of_isAlmostSubadditiveFrom`,
  `IsWeightFun.growthIndex_eq_top_of_isAlmostSubadditiveFrom_half`,
  `IsWeightFun.one_le_growthIndex_of_isAlmostSubadditive`,
  `IsWeightFun.growthIndex_eq_one_of_isAlmostSubadditive_of_isQuasianalytic`) and converses
  (`IsWeightFun.not_isAlmostSubadditiveFrom_of_lt_half`,
  `tendsto_one_div_one_add_log_div_log_two_atTop`,
  `IsWeightFun.exists_isAlmostSubadditiveFrom_of_hasOmega1`,
  `IsWeightFun.growthIndex_pos_iff_isGenAlmostSubadditive`,
  `IsWeightFun.isAlmostSubadditiveFrom_two_mul_of_eventually_le`).
* Power-substituted families (`IsWeightFun.exists_rpow_bound_iff_exists_sq_bound`,
  `IsWeightFun.growthIndex_eq_top_of_exists_sq_bound`, `uncountable_abaninInterval`,
  `IsWeightFun.not_weightEquiv_rpowWeight`, `abanin_main_thm`,
  `abanin_main_thm_of_isQuasianalyticWeightFun`, `gen_abanin_main_thm`) and benchmarks
  (`isBMTWeight_gevreyWeight`, `growthIndex_gevreyWeight`,
  `isNonQuasianalyticWeightFun_gevreyWeight_iff`, `isSubadditiveWeight_gevreyWeight`,
  `not_exists_isAlmostSubadditive_weightEquiv_gevreyWeight`,
  `weightEquiv_gevreyWeight_assocWeightFun_gevreySeq`, `isBMTWeight_logPowerWeight`,
  `growthIndex_logPowerWeight`).

## Source correspondence

Sections 2.2, 3.1, and 3.2 of `Comparisonweightfunction.tex`
(`\label{growthsection}`, `\label{bigOrelation}`, `\label{crucialindexlemma}`,
`\label{almostsubaddgeneral}`, `\label{almostsubadd1}`, `\label{crucialindexlemmarem}`,
`\label{subbaddvsomega}`, `\label{Abaninmainthm}`, `\label{om7}`, `\label{promienentexample}`,
`\label{Abaninmainthmrem}`, `\label{nonquasianalyticweightsequsect}`).

## Implementation notes

In the proof of `\label{Abaninmainthm}` (line 392 of `Comparisonweightfunction.tex`), the printed
choice `K := C - ε` for `(P_{ω, γ})` under `\eqref{om7}` (`ω(t^2) ≤ C ω(t) + C`) has a sign typo;
we take `K := C + 2`, bounding the asymptotic ratio by `C + 1 < K`.

-/

open Filter Topology Asymptotics MeasureTheory
open Ultradifferentiable

namespace Papers.arxiv_2401_10933

namespace Ultradifferentiable

@[expose] public section

/-! ### Equivalence preservation and normalization up to equivalence -/

private lemma isNonQuasianalyticWeightFun_of_weightDominates {σ τ : ℝ → ℝ}
    (hσ : IsWeightFun σ) (hτ : IsWeightFun τ) (hdom : WeightDominates σ τ)
    (hnq : IsNonQuasianalyticWeightFun σ) : IsNonQuasianalyticWeightFun τ := by
  obtain ⟨C, _, hC⟩ := (hσ.weightDominates_iff_exists_linear_bound hτ).mp hdom
  have hint_inv : IntegrableOn (fun t : ℝ ↦ 1 / t ^ 2) (Set.Ici 1) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioi
    change t ^ (-2 : ℝ) = 1 / t ^ 2
    rw [Real.rpow_neg (zero_lt_one.trans ht).le, Real.rpow_two, one_div]
  have hint_dom : IntegrableOn (fun t : ℝ ↦ C * (σ t / t ^ 2) + C * (1 / t ^ 2)) (Set.Ici 1) :=
    (((isNonQuasianalyticWeightFun_iff σ).mp hnq).const_mul C).add (hint_inv.const_mul C)
  have hmeas_ext : Measurable (fun t : ℝ ↦ if 0 ≤ t then τ t else τ 0) :=
    Monotone.measurable fun s t hst ↦ by
      split_ifs with hs ht ht
      exacts [hτ.le_of_le hs hst, absurd (hs.trans hst) ht, hτ.le_of_le le_rfl ht, le_rfl]
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ τ t / t ^ 2) (volume.restrict (Set.Ici 1)) := by
    refine (hmeas_ext.div (measurable_id'.pow_const 2)).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    simp [zero_le_one.trans ht]
  refine (isNonQuasianalyticWeightFun_iff τ).mpr (Integrable.mono' hint_dom hmeas ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  rw [Real.norm_of_nonneg (div_nonneg (hτ.nonneg ht0) (sq_nonneg t))]
  exact (div_le_div_of_nonneg_right (hC t ht0) (sq_nonneg t)).trans_eq (by ring)

/-- Growth condition `(ω_1)` is preserved under asymptotic equivalence `WeightEquiv`. -/
theorem WeightEquiv.hasOmega1_iff {σ τ : ℝ → ℝ} (heq : WeightEquiv σ τ) :
    HasOmega1 σ ↔ HasOmega1 τ := by
  have aux : ∀ {f g : ℝ → ℝ}, WeightEquiv f g → HasOmega1 f → HasOmega1 g := fun {f g} hfg hf ↦ by
    rw [Ultradifferentiable.hasOmega1_iff] at hf ⊢
    exact (((weightDominates_iff f g).mp hfg.1).comp_tendsto
      (tendsto_id.const_mul_atTop zero_lt_two) |>.trans hf).trans
      ((weightDominates_iff g f).mp hfg.2)
  exact ⟨aux heq, aux heq.symm⟩

/-- Growth condition `(ω_2)` is preserved under asymptotic equivalence `WeightEquiv`. -/
theorem WeightEquiv.hasOmega2_iff {σ τ : ℝ → ℝ} (heq : WeightEquiv σ τ) :
    HasOmega2 σ ↔ HasOmega2 τ := by
  rw [Ultradifferentiable.hasOmega2_iff, Ultradifferentiable.hasOmega2_iff]
  exact ⟨fun h ↦ ((weightDominates_iff σ τ).mp heq.1).trans h,
    fun h ↦ ((weightDominates_iff τ σ).mp heq.2).trans h⟩

/-- Growth condition `(ω_3)` is preserved under asymptotic equivalence `WeightEquiv`. -/
theorem WeightEquiv.hasOmega3_iff {σ τ : ℝ → ℝ} (heq : WeightEquiv σ τ) :
    HasOmega3 σ ↔ HasOmega3 τ := by
  rw [Ultradifferentiable.hasOmega3_iff, Ultradifferentiable.hasOmega3_iff]
  exact ⟨fun h ↦ h.trans_isBigO ((weightDominates_iff τ σ).mp heq.2),
    fun h ↦ h.trans_isBigO ((weightDominates_iff σ τ).mp heq.1)⟩

/-- Growth condition `(ω_5)` is preserved under asymptotic equivalence `WeightEquiv`. -/
theorem WeightEquiv.hasOmega5_iff {σ τ : ℝ → ℝ} (heq : WeightEquiv σ τ) :
    HasOmega5 σ ↔ HasOmega5 τ := by
  rw [Ultradifferentiable.hasOmega5_iff, Ultradifferentiable.hasOmega5_iff]
  exact ⟨fun h ↦ ((weightDominates_iff σ τ).mp heq.1).trans_isLittleO h,
    fun h ↦ ((weightDominates_iff τ σ).mp heq.2).trans_isLittleO h⟩

/-- Non-quasianalyticity `(ω_nq)` is preserved under asymptotic equivalence of weight functions. -/
theorem WeightEquiv.isNonQuasianalyticWeightFun_iff {σ τ : ℝ → ℝ} (hσ : IsWeightFun σ)
    (hτ : IsWeightFun τ) (heq : WeightEquiv σ τ) :
    IsNonQuasianalyticWeightFun σ ↔ IsNonQuasianalyticWeightFun τ :=
  ⟨isNonQuasianalyticWeightFun_of_weightDominates hσ hτ heq.1,
    isNonQuasianalyticWeightFun_of_weightDominates hτ hσ heq.2⟩

/-- Quasianalyticity is preserved under asymptotic equivalence of weight functions. -/
theorem WeightEquiv.isQuasianalyticWeightFun_iff {σ τ : ℝ → ℝ} (hσ : IsWeightFun σ)
    (hτ : IsWeightFun τ) (heq : WeightEquiv σ τ) :
    IsQuasianalyticWeightFun σ ↔ IsQuasianalyticWeightFun τ := by
  rw [Ultradifferentiable.isQuasianalyticWeightFun_iff,
    Ultradifferentiable.isQuasianalyticWeightFun_iff, heq.isNonQuasianalyticWeightFun_iff hσ hτ]

/-- Strong non-quasianalyticity `(ω_snq)` is preserved under equivalence of weight functions. -/
theorem WeightEquiv.hasStrongNonQuasianalytic_iff {σ τ : ℝ → ℝ} (hσ : IsWeightFun σ)
    (hτ : IsWeightFun τ) (heq : WeightEquiv σ τ) :
    HasStrongNonQuasianalytic σ ↔ HasStrongNonQuasianalytic τ := by
  rw [← hσ.one_lt_growthIndex_iff_hasStrongNonQuasianalytic,
    ← hτ.one_lt_growthIndex_iff_hasStrongNonQuasianalytic, heq.growthIndex_eq hσ hτ]

/-- Every weight function is equivalent to a normalized weight function vanishing on `[0, 1]`. -/
theorem IsWeightFun.exists_isNormalizedWeightFun_weightEquiv {ω : ℝ → ℝ} (hω : IsWeightFun ω) :
    ∃ σ : ℝ → ℝ, IsWeightFun σ ∧ IsNormalizedWeightFun σ ∧ WeightEquiv ω σ := by
  let σ : ℝ → ℝ := fun t ↦ if t ≤ 1 then 0 else ω t
  have hev : σ =ᶠ[atTop] ω := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht using by simp [σ, not_le.mpr ht]
  refine ⟨σ, (isWeightFun_iff σ).mpr ⟨fun t ht ↦ ?_, fun s hs t ht hst ↦ ?_,
    hω.tendsto_atTop.congr' hev.symm⟩,
    (isNormalizedWeightFun_iff σ).mpr fun t ht ↦ by simp [σ, ht.2],
    (weightEquiv_iff ω σ).mpr ⟨(weightDominates_iff ω σ).mpr
      ((isBigO_refl ω atTop).congr' hev.symm EventuallyEq.rfl),
      (weightDominates_iff σ ω).mpr ((isBigO_refl ω atTop).congr' EventuallyEq.rfl hev.symm)⟩⟩
  · dsimp only [σ]; split_ifs with h1; exacts [le_rfl, hω.nonneg ht]
  · dsimp only [σ]; split_ifs with hs1 ht1 ht1
    exacts [le_rfl, hω.nonneg ht, absurd (hst.trans ht1) hs1, hω.le_of_le hs hst]

/-- Every BMT weight function `ω` is equivalent to a normalized BMT weight vanishing on `[0, 1]`. -/
theorem IsBMTWeight.exists_isNormalizedWeightFun_weightEquiv {ω : ℝ → ℝ} (hω : IsBMTWeight ω) :
    ∃ σ : ℝ → ℝ, IsBMTWeight σ ∧ IsNormalizedWeightFun σ ∧ WeightEquiv ω σ := by
  let σ : ℝ → ℝ := fun t ↦ max 0 (ω t - ω 1)
  have hωW : IsWeightFun ω := hω.isWeightFun
  have hω1_nn : 0 ≤ ω 1 := hωW.nonneg zero_le_one
  have hnorm : IsNormalizedWeightFun σ := (isNormalizedWeightFun_iff σ).mpr fun t ht ↦
    max_eq_left (sub_nonpos.mpr (hωW.le_of_le ht.1 ht.2))
  have hσW : IsWeightFun σ := (isWeightFun_iff σ).mpr ⟨fun _ _ ↦ le_max_left 0 _,
    fun s hs t _ hst ↦ max_le_max_left 0 (sub_le_sub_right (hωW.le_of_le hs hst) (ω 1)),
    tendsto_atTop_mono (fun t ↦ le_max_right 0 (ω t - ω 1))
      (tendsto_atTop_add_const_right atTop (-ω 1) hωW.tendsto_atTop)⟩
  have heq : WeightEquiv ω σ := by
    rw [weightEquiv_iff, weightDominates_iff, weightDominates_iff]
    refine ⟨IsBigO.of_bound 1 ?_, IsBigO.of_bound 2 ?_⟩
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [one_mul, Real.norm_of_nonneg (hσW.nonneg ht), Real.norm_of_nonneg (hωW.nonneg ht)]
      exact max_le (hωW.nonneg ht) (by linarith)
    · filter_upwards [eventually_ge_atTop (0 : ℝ),
        hωW.tendsto_atTop.eventually_ge_atTop (2 * ω 1)] with t ht hωt
      rw [Real.norm_of_nonneg (hωW.nonneg ht), Real.norm_of_nonneg (hσW.nonneg ht)]
      linarith [le_max_right 0 (ω t - ω 1)]
  have hconv : HasOmega4 σ := (hasOmega4_iff σ).mpr ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp only [σ, smul_eq_mul]
    refine max_le (add_nonneg (mul_nonneg ha (le_max_left 0 _))
      (mul_nonneg hb (le_max_left 0 _))) ?_
    have hstep := ((hasOmega4_iff ω).mp hω.hasOmega4).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hstep
    linarith [mul_le_mul_of_nonneg_left (le_max_right 0 (ω (Real.exp x) - ω 1)) ha,
      mul_le_mul_of_nonneg_left (le_max_right 0 (ω (Real.exp y) - ω 1)) hb,
      show ω 1 = (a + b) * ω 1 by rw [hab, one_mul]]⟩
  exact ⟨σ, (isBMTWeight_iff σ).mpr ⟨hσW,
    continuousOn_const.sup (hω.continuousOn.sub continuousOn_const), hnorm.map_zero,
    heq.hasOmega1_iff.mp hω.hasOmega1, heq.hasOmega3_iff.mp hω.hasOmega3, hconv⟩, hnorm, heq⟩

/-! ### Growth index bounds under (generalized) almost subadditivity -/

private lemma ofReal_le_growthIndex_of_forall_lt {ω : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (h : ∀ γ : ℝ, 0 < γ → γ < b → ENNReal.ofReal γ ≤ growthIndex ω) :
    ENNReal.ofReal b ≤ growthIndex ω := by
  by_contra! hlt; obtain ⟨x, hgx, hxb⟩ := exists_between hlt
  have hx_pos : 0 < x := zero_le.trans_lt hgx
  have hx_top : x ≠ ⊤ := (hxb.trans_le le_top).ne
  have hxt_pos : 0 < x.toReal := ENNReal.toReal_pos hx_pos.ne' hx_top
  have hxt_lt : x.toReal < b := by
    rwa [← ENNReal.ofReal_lt_ofReal_iff hb, ENNReal.ofReal_toReal hx_top]
  exact hgx.not_ge (ENNReal.ofReal_toReal hx_top ▸ h x.toReal hxt_pos hxt_lt)

private lemma growthIndex_eq_top_of_forall_pos {ω : ℝ → ℝ}
    (h : ∀ γ : ℝ, 0 < γ → HasGrowthProp ω γ) : growthIndex ω = ⊤ := by
  by_contra hne; let γ : ℝ := (growthIndex ω).toReal + 1
  have hγ_pos : 0 < γ := by
    have := ENNReal.toReal_nonneg (a := growthIndex ω); dsimp only [γ]; linarith
  have hle : ENNReal.ofReal γ ≤ ENNReal.ofReal (growthIndex ω).toReal :=
    (ENNReal.ofReal_toReal hne).symm ▸ ofReal_le_growthIndex hγ_pos (h γ hγ_pos)
  have hle_real := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
  dsimp only [γ] at hle_real; linarith

/-- Positivity of `log 2 / (log 2 + log q₀)` for `q₀ > 1 / 2`. -/
theorem log_two_div_log_two_add_log_pos {q₀ : ℝ} (hq₀ : 1 / 2 < q₀) :
    0 < Real.log 2 / (Real.log 2 + Real.log q₀) := by
  rw [← Real.log_mul two_pos.ne' (by linarith : (0 : ℝ) < q₀).ne']
  exact div_pos (Real.log_pos one_lt_two) (Real.log_pos (by linarith))

/-- Algebraic identity `log 2 / (log 2 + log q₀) = 1 / (1 + log q₀ / log 2)` for `q₀ > 1 / 2`. -/
theorem log_two_div_log_two_add_log_eq {q₀ : ℝ} (hq₀ : 1 / 2 < q₀) :
    Real.log 2 / (Real.log 2 + Real.log q₀) = 1 / (1 + Real.log q₀ / Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsum : 0 < Real.log 2 + Real.log q₀ := by
    rw [← Real.log_mul two_pos.ne' (by linarith : (0 : ℝ) < q₀).ne']
    exact Real.log_pos (by linarith)
  have hden : 0 < 1 + Real.log q₀ / Real.log 2 := by
    rw [show 1 + Real.log q₀ / Real.log 2 = (Real.log 2 + Real.log q₀) / Real.log 2 by
      field_simp [hlog2.ne']]
    exact div_pos hsum hlog2
  rw [div_eq_div_iff hsum.ne' hden.ne']; field_simp [hlog2.ne']

private lemma hasGrowthProp_of_isAlmostSubadditiveFrom_aux {ω : ℝ → ℝ} {q₀ γ : ℝ}
    (hω : IsWeightFun ω) (h : IsAlmostSubadditiveFrom q₀ ω) (hγ : 0 < γ)
    (h2q : 2 * q₀ < (2 : ℝ) ^ (1 / γ)) : HasGrowthProp ω γ := by
  let K : ℝ := (2 : ℝ) ^ (1 / γ)
  have hK1 : 1 < K := Real.one_lt_rpow one_lt_two (one_div_pos.mpr hγ)
  have hKγ : K ^ γ = 2 := by
    dsimp only [K]; rw [← Real.rpow_mul zero_le_two, one_div_mul_cancel hγ.ne', Real.rpow_one]
  let q : ℝ := (2 * q₀ + K) / 4; let c : ℝ := (2 * q + K) / 2
  have hdiff_pos : 0 < c - 2 * q := by dsimp only [c, q, K]; linarith
  obtain ⟨C, _, hC⟩ := (isAlmostSubadditiveFrom_iff q₀ ω).mp h q (by dsimp only [q, K]; linarith)
  refine hω.hasGrowthProp_iff_exists_eventually_le.mpr
    ⟨K, hK1, c, by dsimp only [c, q, K]; linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    hω.tendsto_atTop.eventually_ge_atTop (C / (c - 2 * q))] with t ht0 hωt
  have htt := hC t ht0 t ht0
  rw [← two_mul] at htt; rw [hKγ]; linarith [(div_le_iff₀' hdiff_pos).mp hωt]

/-- If `ω` satisfies `IsAlmostSubadditiveFrom q₀ ω` with `q₀ > 1 / 2`, then
`log 2 / (log 2 + log q₀) ≤ γ(ω)`. -/
theorem IsWeightFun.ofReal_le_growthIndex_of_isAlmostSubadditiveFrom {ω : ℝ → ℝ} {q₀ : ℝ}
    (hω : IsWeightFun ω) (hq₀ : 1 / 2 < q₀) (h : IsAlmostSubadditiveFrom q₀ ω) :
    ENNReal.ofReal (Real.log 2 / (Real.log 2 + Real.log q₀)) ≤ growthIndex ω := by
  have hsum_eq : Real.log 2 + Real.log q₀ = Real.log (2 * q₀) :=
    (Real.log_mul two_pos.ne' (by linarith : (0 : ℝ) < q₀).ne').symm
  have hlog2q : 0 < Real.log (2 * q₀) := Real.log_pos (by linarith)
  refine ofReal_le_growthIndex_of_forall_lt (log_two_div_log_two_add_log_pos hq₀)
    fun γ hγ hγ_lt ↦ ofReal_le_growthIndex hγ
      (hasGrowthProp_of_isAlmostSubadditiveFrom_aux hω h hγ ?_)
  rw [hsum_eq] at hγ_lt
  have hlog_lt : Real.log (2 * q₀) < Real.log ((2 : ℝ) ^ (1 / γ)) := by
    rw [Real.log_rpow two_pos, one_div_mul_eq_div, lt_div_iff₀ hγ]
    linarith [(lt_div_iff₀ hlog2q).mp hγ_lt]
  exact (Real.log_lt_log_iff (by positivity) (Real.rpow_pos_of_pos two_pos _)).mp hlog_lt

/-- If a weight function `ω` satisfies `IsAlmostSubadditiveFrom (1 / 2) ω`, then `γ(ω) = ⊤`. -/
theorem IsWeightFun.growthIndex_eq_top_of_isAlmostSubadditiveFrom_half {ω : ℝ → ℝ}
    (hω : IsWeightFun ω) (h : IsAlmostSubadditiveFrom (1 / 2) ω) : growthIndex ω = ⊤ :=
  growthIndex_eq_top_of_forall_pos fun γ hγ ↦ hasGrowthProp_of_isAlmostSubadditiveFrom_aux hω h hγ
    (by linarith [Real.one_lt_rpow one_lt_two (one_div_pos.mpr hγ)])

/-- Generalized almost subadditivity of a weight function implies `0 < γ(ω)`. -/
theorem IsWeightFun.growthIndex_pos_of_isGenAlmostSubadditive {ω : ℝ → ℝ} (hω : IsWeightFun ω)
    (h : IsGenAlmostSubadditive ω) : 0 < growthIndex ω := by
  rcases (isGenAlmostSubadditive_iff ω).mp h with ⟨q₀, hq₀, hasub⟩
  rcases eq_or_lt_of_le hq₀ with hq_eq | hq_lt
  · rw [← hq_eq] at hasub; rw [hω.growthIndex_eq_top_of_isAlmostSubadditiveFrom_half hasub]
    exact ENNReal.zero_lt_top
  · exact (ENNReal.ofReal_pos.mpr (log_two_div_log_two_add_log_pos hq_lt)).trans_le
      (hω.ofReal_le_growthIndex_of_isAlmostSubadditiveFrom hq_lt hasub)

/-- Generalized almost subadditivity of a weight function implies `(ω_1)`. -/
theorem IsWeightFun.hasOmega1_of_isGenAlmostSubadditive {ω : ℝ → ℝ} (hω : IsWeightFun ω)
    (h : IsGenAlmostSubadditive ω) : HasOmega1 ω :=
  hω.growthIndex_pos_iff_hasOmega1.mp (hω.growthIndex_pos_of_isGenAlmostSubadditive h)

/-- Every almost subadditive weight function `ω` satisfies `1 ≤ γ(ω)`. -/
theorem IsWeightFun.one_le_growthIndex_of_isAlmostSubadditive {ω : ℝ → ℝ} (hω : IsWeightFun ω)
    (h : IsAlmostSubadditive ω) : 1 ≤ growthIndex ω := by
  have hbound := hω.ofReal_le_growthIndex_of_isAlmostSubadditiveFrom (q₀ := 1) (by norm_num)
    (isAlmostSubadditive_def ω ▸ h)
  rwa [Real.log_one, add_zero, div_self (Real.log_pos one_lt_two).ne', ENNReal.ofReal_one] at hbound

/-- Every almost subadditive quasianalytic weight function `ω` satisfies `γ(ω) = 1`. -/
theorem IsWeightFun.growthIndex_eq_one_of_isAlmostSubadditive_of_isQuasianalytic {ω : ℝ → ℝ}
    (hω : IsWeightFun ω) (hasub : IsAlmostSubadditive ω) (hqa : IsQuasianalyticWeightFun ω) :
    growthIndex ω = 1 :=
  le_antisymm (hω.growthIndex_le_one_of_isQuasianalyticWeightFun hqa)
    (hω.one_le_growthIndex_of_isAlmostSubadditive hasub)

/-! ### Criticality of `1 / 2`, asymptotic limit, and partial converses -/

/-- No weight function satisfies `IsAlmostSubadditiveFrom q₀ ω` for `q₀ < 1 / 2`. -/
theorem IsWeightFun.not_isAlmostSubadditiveFrom_of_lt_half {ω : ℝ → ℝ} {q₀ : ℝ}
    (hω : IsWeightFun ω) (hq₀ : q₀ < 1 / 2) : ¬ IsAlmostSubadditiveFrom q₀ ω := by
  intro h; let q : ℝ := (max q₀ 0 + 1 / 2) / 2
  have hq_gt : q₀ < q := by have := le_max_left q₀ 0; dsimp only [q]; linarith
  have hq_lt : q < 1 / 2 := by
    have : max q₀ 0 < 1 / 2 := max_lt hq₀ (by norm_num); dsimp only [q]; linarith
  obtain ⟨C, _, hC⟩ := (isAlmostSubadditiveFrom_iff q₀ ω).mp h q hq_gt
  have hpos : 0 < 1 - 2 * q := by linarith
  obtain ⟨t, ht0, hωt⟩ := (eventually_ge_atTop (0 : ℝ) |>.and
    (hω.tendsto_atTop.eventually_gt_atTop (C / (1 - 2 * q)))).exists
  have hle : ω t ≤ ω (2 * t) := hω.le_of_le ht0 (by linarith)
  have hdouble := hC t ht0 t ht0
  rw [← two_mul] at hdouble; linarith [(div_lt_iff₀' hpos).mp hωt]

/-- As `q₀ → +∞`, the lower bound `1 / (1 + log q₀ / log 2)` tends to `0`. -/
theorem tendsto_one_div_one_add_log_div_log_two_atTop :
    Tendsto (fun q₀ : ℝ ↦ 1 / (1 + Real.log q₀ / Real.log 2)) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1
    (Real.tendsto_log_atTop.atTop_div_const (Real.log_pos one_lt_two)))).congr
    fun _ ↦ (one_div _).symm

private lemma add_bound_via_max {ω : ℝ → ℝ} (hω : IsWeightFun ω) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) : ω (s + t) ≤ ω (2 * max s t) ∧ ω (max s t) ≤ ω s + ω t := by
  refine ⟨hω.le_of_le (add_nonneg hs ht)
    (by have := le_max_left s t; have := le_max_right s t; linarith), ?_⟩
  rcases max_cases s t with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
  · linarith [hω.nonneg ht]
  · linarith [hω.nonneg hs]

/-- Partial converse via `(ω_1)`: if `ω` satisfies `HasOmega1 ω`, then there exists `L ≥ 1` with
`ω(2 * t) ≤ L * ω(t) + L` for `t ≥ 0` and `IsAlmostSubadditiveFrom L ω`. -/
theorem IsWeightFun.exists_isAlmostSubadditiveFrom_of_hasOmega1 {ω : ℝ → ℝ} (hω : IsWeightFun ω)
    (h : HasOmega1 ω) :
    ∃ L ≥ 1, (∀ t ≥ 0, ω (2 * t) ≤ L * ω t + L) ∧ IsAlmostSubadditiveFrom L ω := by
  obtain ⟨L, hL1, hL⟩ := hω.hasOmega1_iff_exists_linear_bound.mp h
  refine ⟨L, hL1, hL,
    (isAlmostSubadditiveFrom_iff L ω).mpr fun q hq ↦ ⟨L, hL1, fun s hs t ht ↦ ?_⟩⟩
  obtain ⟨hst, hmax_le⟩ := add_bound_via_max hω hs ht
  nlinarith [add_nonneg (hω.nonneg hs) (hω.nonneg ht), hL (max s t) (hs.trans (le_max_left s t))]

/-- Partial converse via `0 < γ(ω)`: if `0 < γ(ω)`, there exists `L ≥ 1` with
`ω(2 * t) ≤ L * ω(t) + L` for `t ≥ 0` and `IsAlmostSubadditiveFrom L ω`. -/
theorem IsWeightFun.exists_isAlmostSubadditiveFrom_of_growthIndex_pos {ω : ℝ → ℝ}
    (hω : IsWeightFun ω) (h : 0 < growthIndex ω) :
    ∃ L ≥ 1, (∀ t ≥ 0, ω (2 * t) ≤ L * ω t + L) ∧ IsAlmostSubadditiveFrom L ω :=
  hω.exists_isAlmostSubadditiveFrom_of_hasOmega1 (hω.growthIndex_pos_iff_hasOmega1.mp h)

/-- For a weight function `ω`, `0 < γ(ω)` holds iff `ω` is generalized almost subadditive. -/
theorem IsWeightFun.growthIndex_pos_iff_isGenAlmostSubadditive {ω : ℝ → ℝ} (hω : IsWeightFun ω) :
    0 < growthIndex ω ↔ IsGenAlmostSubadditive ω := by
  refine ⟨fun h ↦ ?_, hω.growthIndex_pos_of_isGenAlmostSubadditive⟩
  obtain ⟨L, hL1, -, hasub⟩ := hω.exists_isAlmostSubadditiveFrom_of_growthIndex_pos h
  exact (isGenAlmostSubadditive_iff ω).mpr ⟨L, by linarith, hasub⟩

/-- For a weight function `ω`, `(ω_1)` holds iff `ω` is generalized almost subadditive. -/
theorem IsWeightFun.hasOmega1_iff_isGenAlmostSubadditive {ω : ℝ → ℝ} (hω : IsWeightFun ω) :
    HasOmega1 ω ↔ IsGenAlmostSubadditive ω :=
  hω.growthIndex_pos_iff_hasOmega1.symm.trans hω.growthIndex_pos_iff_isGenAlmostSubadditive

/-- If `ω` satisfies `ω(2 * t) ≤ 2 * q * ω(t)` eventually for every `q > q₀` (`q₀ > 0`), then
`IsAlmostSubadditiveFrom (2 * q₀) ω` holds. -/
theorem IsWeightFun.isAlmostSubadditiveFrom_two_mul_of_eventually_le {ω : ℝ → ℝ} {q₀ : ℝ}
    (hω : IsWeightFun ω) (hq₀ : 0 < q₀) (h : ∀ q > q₀, ∀ᶠ t in atTop, ω (2 * t) ≤ 2 * q * ω t) :
    IsAlmostSubadditiveFrom (2 * q₀) ω := by
  rw [isAlmostSubadditiveFrom_iff]; intro r hr
  have hr_pos : 0 < r := by linarith
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (h (r / 2) (by linarith))
  let T₁ : ℝ := max T₀ 0; let C : ℝ := max 1 (ω (2 * T₁))
  refine ⟨C, le_max_left _ _, fun s hs t ht ↦ ?_⟩
  obtain ⟨hst, hmax_le⟩ := add_bound_via_max hω hs ht
  have hm0 : 0 ≤ max s t := hs.trans (le_max_left s t)
  have hnn : 0 ≤ ω s + ω t := add_nonneg (hω.nonneg hs) (hω.nonneg ht)
  rcases le_total (max s t) T₁ with hm_le | hm_ge
  · have h1 : ω (2 * max s t) ≤ C :=
      (hω.le_of_le (by positivity) (by linarith)).trans (le_max_right _ _)
    nlinarith
  · have h1 : ω (2 * max s t) ≤ r * ω (max s t) :=
      (hT₀ (max s t) ((le_max_left T₀ 0).trans hm_ge)).trans_eq (by ring)
    nlinarith [le_max_left 1 (ω (2 * T₁))]

/-! ### Power-substituted families without almost subadditive equivalents -/

private lemma exists_rpow_bound_of_exists_rpow_bound {ω : ℝ → ℝ} (hω : IsWeightFun ω) {s u : ℝ}
    (hs : 1 < s) (hu : 0 < u) (h : ∃ C ≥ 1, ∀ t ≥ 0, ω (t ^ s) ≤ C * ω t + C) :
    ∃ C ≥ 1, ∀ t ≥ 0, ω (t ^ u) ≤ C * ω t + C := by
  obtain ⟨C, hC1, hC⟩ := h
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hiter : ∀ n : ℕ, ∃ A ≥ 1, ∀ t ≥ 0, ω (t ^ (s ^ n)) ≤ A * ω t + A := fun n ↦ by
    induction n with
    | zero => exact ⟨1, le_rfl, fun t _ ↦ by rw [pow_zero, Real.rpow_one, one_mul]; linarith⟩
    | succ m ih =>
      obtain ⟨A, hA1, hA⟩ := ih
      refine ⟨C * A + C, by nlinarith, fun t ht ↦ ?_⟩
      rw [pow_succ, Real.rpow_mul ht]
      nlinarith [hC (t ^ (s ^ m)) (Real.rpow_nonneg ht _),
        mul_le_mul_of_nonneg_left (hA t ht) hC0, hω.nonneg ht]
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hs).eventually_ge_atTop u).exists
  obtain ⟨A, hA1, hA⟩ := hiter n
  let B : ℝ := max A (ω 1)
  have hB1 : 1 ≤ B := hA1.trans (le_max_left A (ω 1))
  refine ⟨B, hB1, fun t ht ↦ ?_⟩
  have hωt : 0 ≤ ω t := hω.nonneg ht
  rcases le_total t 1 with ht1 | ht1
  · nlinarith [(hω.le_of_le (Real.rpow_nonneg ht u) (Real.rpow_le_one ht ht1 hu.le)).trans
      (le_max_right A (ω 1)), zero_le_one.trans hB1]
  · nlinarith [hω.le_of_le (Real.rpow_nonneg ht u) (Real.rpow_le_rpow_of_exponent_le ht1 hn),
      hA t ht, le_max_left A (ω 1)]

/-- For a weight function `ω` and `r > 1`, `ω(t^r) ≤ C * ω(t) + C` holds iff `ω(t^2) ≤ C * ω(t) + C`
holds. -/
theorem IsWeightFun.exists_rpow_bound_iff_exists_sq_bound {ω : ℝ → ℝ} (hω : IsWeightFun ω) {r : ℝ}
    (hr : 1 < r) : (∃ C ≥ 1, ∀ t ≥ 0, ω (t ^ r) ≤ C * ω t + C) ↔
      (∃ C ≥ 1, ∀ t ≥ 0, ω (t ^ 2) ≤ C * ω t + C) := by
  have hsq : (∃ C ≥ 1, ∀ t ≥ 0, ω (t ^ (2 : ℝ)) ≤ C * ω t + C) ↔
      (∃ C ≥ 1, ∀ t ≥ 0, ω (t ^ 2) ≤ C * ω t + C) := by simp only [Real.rpow_two]
  exact ⟨fun h ↦ hsq.mp (exists_rpow_bound_of_exists_rpow_bound hω hr two_pos h),
    fun h ↦ exists_rpow_bound_of_exists_rpow_bound hω one_lt_two (zero_lt_one.trans hr)
      (hsq.mpr h)⟩

/-- If `ω` satisfies `ω(t^2) ≤ C * ω(t) + C` for all `t ≥ 0` with `C ≥ 1`, then `γ(ω) = ⊤`. -/
theorem IsWeightFun.growthIndex_eq_top_of_exists_sq_bound {ω : ℝ → ℝ} (hω : IsWeightFun ω)
    (h : ∃ C ≥ 1, ∀ t ≥ 0, ω (t ^ 2) ≤ C * ω t + C) : growthIndex ω = ⊤ := by
  obtain ⟨C, hC1, hC⟩ := h; let K : ℝ := C + 2
  have hK1 : 1 < K := by dsimp only [K]; linarith
  refine growthIndex_eq_top_of_forall_pos fun γ _ ↦ hω.hasGrowthProp_iff_exists_eventually_le.mpr
    ⟨K, hK1, C + 1, by dsimp only [K]; linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (max (K ^ γ) 1),
    hω.tendsto_atTop.eventually_ge_atTop C] with t ht hωC
  have ht0 : 0 ≤ t := zero_le_one.trans ((le_max_right _ _).trans ht)
  have hKt : K ^ γ * t ≤ t ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans ht) ht0
  have hKpos : 0 ≤ K ^ γ * t := mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hK1.le) γ) ht0
  have hstep := (hω.le_of_le hKpos hKt).trans (hC t ht0)
  rw [add_one_mul]; linarith

private lemma uncountable_Ioo_real {a b : ℝ} (hab : a < b) : Uncountable (Set.Ioo a b) := by
  refine not_countable_iff.mp fun hc ↦ ?_
  have hvol : volume (Set.Ioo a b) = 0 := Set.Countable.measure_zero hc.to_set volume
  rw [Real.volume_Ioo] at hvol
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol

private lemma uncountable_Ioi_zero : Uncountable (Set.Ioi (0 : ℝ)) :=
  have : Uncountable (Set.Ioo (0 : ℝ) 1) := uncountable_Ioo_real zero_lt_one
  (Set.inclusion_injective (Set.Ioo_subset_Ioi_self : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi 0)).uncountable

/-- Whenever `γ(ω) ≠ ⊤`, the parameter interval `abaninInterval ω` is uncountable. -/
theorem uncountable_abaninInterval {ω : ℝ → ℝ} (hfin : growthIndex ω ≠ ⊤) :
    Uncountable (abaninInterval ω) := by
  rw [abaninInterval_def]; split_ifs with h0
  exacts [uncountable_Ioi_zero, uncountable_Ioo_real (inv_pos.mpr (ENNReal.toReal_pos h0 hfin))]

/-- For a weight function `ω` and `a ∈ abaninInterval ω`, `γ(ω^{1/a}) < 1`. -/
theorem IsWeightFun.growthIndex_rpowWeight_lt_one_of_mem_abaninInterval {ω : ℝ → ℝ}
    (hω : IsWeightFun ω) {a : ℝ} (ha : a ∈ abaninInterval ω) :
    growthIndex (Ultradifferentiable.rpowWeight ω a) < 1 := by
  obtain ⟨ha_pos, hlt⟩ := mem_abaninInterval_iff.mp ha; rwa [hω.growthIndex_rpowWeight ha_pos]

/-- For `a ∈ abaninInterval ω`, no weight function equivalent to `rpowWeight ω a` is almost
subadditive. -/
theorem IsWeightFun.not_exists_weightEquiv_isAlmostSubadditive_rpowWeight {ω : ℝ → ℝ}
    (hω : IsWeightFun ω) {a : ℝ} (ha : a ∈ abaninInterval ω) :
    ¬ ∃ σ : ℝ → ℝ, IsWeightFun σ ∧ WeightEquiv σ (Ultradifferentiable.rpowWeight ω a) ∧
      IsAlmostSubadditive σ := by
  rintro ⟨σ, hσ, heq, hasub⟩
  have h1 : 1 ≤ growthIndex σ := hσ.one_le_growthIndex_of_isAlmostSubadditive hasub
  rw [heq.growthIndex_eq hσ (hω.rpowWeight (mem_abaninInterval_iff.mp ha).1)] at h1
  exact (hω.growthIndex_rpowWeight_lt_one_of_mem_abaninInterval ha).not_ge h1

/-- For `a ∈ abaninInterval ω`, `rpowWeight ω a` is not almost subadditive. -/
theorem IsWeightFun.not_isAlmostSubadditive_rpowWeight {ω : ℝ → ℝ} (hω : IsWeightFun ω) {a : ℝ}
    (ha : a ∈ abaninInterval ω) : ¬ IsAlmostSubadditive (Ultradifferentiable.rpowWeight ω a) :=
  fun hasub ↦ hω.not_exists_weightEquiv_isAlmostSubadditive_rpowWeight ha
    ⟨_, hω.rpowWeight (mem_abaninInterval_iff.mp ha).1, WeightEquiv.refl _, hasub⟩

/-- If `ω` is a weight function with `γ(ω) ≠ ⊤`, then `rpowWeight ω a₁` and `rpowWeight ω a₂` are
not asymptotically equivalent for any distinct `a₁, a₂ > 0`. -/
theorem IsWeightFun.not_weightEquiv_rpowWeight {ω : ℝ → ℝ} (hω : IsWeightFun ω)
    (hfin : growthIndex ω ≠ ⊤) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hne : a₁ ≠ a₂) :
    ¬ WeightEquiv (Ultradifferentiable.rpowWeight ω a₁) (Ultradifferentiable.rpowWeight ω a₂) := by
  suffices hlt : ∀ {b₁ b₂ : ℝ}, 0 < b₂ → b₂ < b₁ →
      ¬ WeightEquiv (Ultradifferentiable.rpowWeight ω b₁)
          (Ultradifferentiable.rpowWeight ω b₂) by
    rcases lt_or_gt_of_ne hne with h12 | h21
    exacts [fun heq ↦ hlt ha₁ h12 heq.symm, hlt ha₂ h21]
  intro b₁ b₂ hb₂ hb₂₁ heq
  have hb₁ : 0 < b₁ := hb₂.trans hb₂₁
  obtain ⟨C, hC1, hC⟩ :=
    ((hω.rpowWeight hb₁).weightDominates_iff_exists_linear_bound (hω.rpowWeight hb₂)).mp heq.1
  have hpow : ∃ C ≥ 1, ∀ t ≥ 0, ω (t ^ (b₁ / b₂)) ≤ C * ω t + C := ⟨C, hC1, fun t ht ↦ by
    have hstep := hC (t ^ b₁) (Real.rpow_nonneg ht b₁)
    rwa [rpowWeight_apply, rpowWeight_apply, ← Real.rpow_mul ht, ← Real.rpow_mul ht,
      mul_one_div_cancel hb₁.ne', Real.rpow_one, mul_one_div] at hstep⟩
  exact hfin (hω.growthIndex_eq_top_of_exists_sq_bound
    ((hω.exists_rpow_bound_iff_exists_sq_bound ((one_lt_div hb₂).mpr hb₂₁)).mp hpow))

/-- Pairwise non-equivalence of `rpowWeight ω a₁` and `rpowWeight ω a₂` on `abaninInterval ω`. -/
theorem IsWeightFun.not_weightEquiv_rpowWeight_of_mem_abaninInterval {ω : ℝ → ℝ}
    (hω : IsWeightFun ω) {a₁ a₂ : ℝ} (ha₁ : a₁ ∈ abaninInterval ω) (ha₂ : a₂ ∈ abaninInterval ω)
    (hne : a₁ ≠ a₂) :
    ¬ WeightEquiv (Ultradifferentiable.rpowWeight ω a₁) (Ultradifferentiable.rpowWeight ω a₂) := by
  obtain ⟨ha₁_pos, hlt⟩ := mem_abaninInterval_iff.mp ha₁
  have hfin : growthIndex ω ≠ ⊤ := fun htop ↦
    not_top_lt (by rwa [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha₁_pos).ne'] at hlt)
  exact hω.not_weightEquiv_rpowWeight hfin ha₁_pos (mem_abaninInterval_iff.mp ha₂).1 hne

/-- `rpowWeight ω a` is a BMT weight for `hω : IsBMTWeight ω` and `a ∈ abaninInterval ω`. -/
theorem IsBMTWeight.rpowWeight_of_mem_abaninInterval {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {a : ℝ}
    (ha : a ∈ abaninInterval ω) : IsBMTWeight (Ultradifferentiable.rpowWeight ω a) :=
  hω.rpowWeight (mem_abaninInterval_iff.mp ha).1

/-- `rpowWeight ω a` is normalized for `hω : IsNormalizedWeightFun ω` and `a ∈ abaninInterval ω`. -/
theorem IsNormalizedWeightFun.rpowWeight_of_mem_abaninInterval {ω : ℝ → ℝ}
    (hω : IsNormalizedWeightFun ω) {a : ℝ} (ha : a ∈ abaninInterval ω) :
    IsNormalizedWeightFun (Ultradifferentiable.rpowWeight ω a) :=
  hω.rpowWeight (mem_abaninInterval_iff.mp ha).1

/-- For any weight function `ω` with `γ(ω) ≠ ⊤`, `abaninInterval ω` indexes an uncountable family
of pairwise non-equivalent weight functions `rpowWeight ω a` none of which is asymptotically
equivalent to an almost subadditive weight function, preserving BMT and normalization properties. -/
theorem abanin_main_thm {ω : ℝ → ℝ} (hω : IsWeightFun ω) (hfin : growthIndex ω ≠ ⊤) :
    Uncountable (abaninInterval ω) ∧
      (∀ a ∈ abaninInterval ω, IsWeightFun (rpowWeight ω a) ∧ growthIndex (rpowWeight ω a) < 1 ∧
        (¬ ∃ σ : ℝ → ℝ, IsWeightFun σ ∧ WeightEquiv σ (rpowWeight ω a) ∧ IsAlmostSubadditive σ) ∧
        ¬ IsAlmostSubadditive (rpowWeight ω a)) ∧
      (∀ a₁ ∈ abaninInterval ω, ∀ a₂ ∈ abaninInterval ω,
        a₁ ≠ a₂ → ¬ WeightEquiv (rpowWeight ω a₁) (rpowWeight ω a₂)) ∧
      (IsBMTWeight ω → ∀ a ∈ abaninInterval ω, IsBMTWeight (rpowWeight ω a)) ∧
      (IsNormalizedWeightFun ω → ∀ a ∈ abaninInterval ω, IsNormalizedWeightFun (rpowWeight ω a)) :=
  ⟨uncountable_abaninInterval hfin,
    fun _ ha ↦ ⟨hω.rpowWeight (mem_abaninInterval_iff.mp ha).1,
      hω.growthIndex_rpowWeight_lt_one_of_mem_abaninInterval ha,
      hω.not_exists_weightEquiv_isAlmostSubadditive_rpowWeight ha,
      hω.not_isAlmostSubadditive_rpowWeight ha⟩,
    fun _ ha₁ _ ha₂ hne ↦ hω.not_weightEquiv_rpowWeight_of_mem_abaninInterval ha₁ ha₂ hne,
    fun hBMT _ ha ↦ hBMT.rpowWeight_of_mem_abaninInterval ha,
    fun hN _ ha ↦ hN.rpowWeight_of_mem_abaninInterval ha⟩

/-! ### Gevrey and logarithmic-power benchmark weights -/

/-- The Gevrey weight function `ω_s(t) = (max t 0)^{1/s}`. -/
noncomputable def gevreyWeight (s : ℝ) (t : ℝ) : ℝ := (max t 0) ^ (1 / s)
theorem gevreyWeight_def (s t : ℝ) : gevreyWeight s t = (max t 0) ^ (1 / s) := rfl
@[simp, grind =]
theorem gevreyWeight_apply (s t : ℝ) : gevreyWeight s t = (max t 0) ^ (1 / s) := rfl

/-- Evaluation of `gevreyWeight s t` for `t ≥ 0`. -/
theorem gevreyWeight_of_nonneg {s t : ℝ} (ht : 0 ≤ t) : gevreyWeight s t = t ^ (1 / s) := by
  rw [gevreyWeight_apply, max_eq_left ht]

/-- For every `s > 0`, `gevreyWeight s` is a weight function. -/
theorem isWeightFun_gevreyWeight {s : ℝ} (hs : 0 < s) : IsWeightFun (gevreyWeight s) := by
  have hs_inv : 0 < 1 / s := one_div_pos.mpr hs
  refine (isWeightFun_iff _).mpr ⟨fun t _ ↦ Real.rpow_nonneg (le_max_right t 0) _,
    fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ ?_, (tendsto_rpow_atTop hs_inv).congr' ?_⟩
  · rw [gevreyWeight_of_nonneg ht₁, gevreyWeight_of_nonneg ht₂]
    exact Real.rpow_le_rpow ht₁ ht₁₂ hs_inv.le
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (gevreyWeight_of_nonneg ht).symm

/-- For every `s > 0`, `gevreyWeight s` is a BMT weight function. -/
theorem isBMTWeight_gevreyWeight {s : ℝ} (hs : 0 < s) : IsBMTWeight (gevreyWeight s) := by
  have hs_inv : 0 < 1 / s := one_div_pos.mpr hs
  have hW : IsWeightFun (gevreyWeight s) := isWeightFun_gevreyWeight hs
  refine (isBMTWeight_iff _).mpr ⟨hW, ?_, ?_, ?_, ?_, ?_⟩
  · exact (funext (gevreyWeight_apply s)).symm ▸
      (continuousOn_id.sup continuousOn_const).rpow_const fun _ _ ↦ Or.inr hs_inv.le
  · rw [gevreyWeight_apply, max_self, Real.zero_rpow hs_inv.ne']
  · rw [hasOmega1_iff]; refine IsBigO.of_bound ((2 : ℝ) ^ (1 / s)) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (hW.nonneg (by positivity)), Real.norm_of_nonneg (hW.nonneg ht),
      gevreyWeight_of_nonneg (by positivity), gevreyWeight_of_nonneg ht,
      Real.mul_rpow zero_le_two ht]
  · rw [hasOmega3_iff]; refine (isLittleO_log_rpow_atTop hs_inv).congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (gevreyWeight_of_nonneg ht).symm
  · rw [hasOmega4_iff]
    refine (convexOn_exp.comp_linearMap (LinearMap.lsmul ℝ ℝ (1 / s))).congr fun t _ ↦ ?_
    simp only [Function.comp_apply, LinearMap.lsmul_apply, smul_eq_mul]
    rw [gevreyWeight_of_nonneg (Real.exp_pos t).le, ← Real.exp_mul, mul_comm]

/-- For every `s > 0`, the growth index of `gevreyWeight s` is `ENNReal.ofReal s`. -/
theorem growthIndex_gevreyWeight {s : ℝ} (hs : 0 < s) :
    growthIndex (gevreyWeight s) = ENNReal.ofReal s := by
  have hW : IsWeightFun (gevreyWeight s) := isWeightFun_gevreyWeight hs
  apply le_antisymm
  · rw [growthIndex_le_iff]; intro γ hγ hP
    obtain ⟨K, hK1, c, hcK, hev⟩ := hW.hasGrowthProp_iff_exists_eventually_le.mp hP
    obtain ⟨t, ht_pos, hle⟩ := (eventually_gt_atTop (0 : ℝ) |>.and hev).exists
    have hK_pos : 0 < K := zero_lt_one.trans hK1
    have hKγ_pos : 0 < K ^ γ := Real.rpow_pos_of_pos hK_pos γ
    rw [gevreyWeight_of_nonneg (mul_pos hKγ_pos ht_pos).le, gevreyWeight_of_nonneg ht_pos.le,
      Real.mul_rpow hKγ_pos.le ht_pos.le, ← Real.rpow_mul hK_pos.le, mul_one_div] at hle
    have hKc : K ^ (γ / s) ≤ c := le_of_mul_le_mul_right hle (Real.rpow_pos_of_pos ht_pos _)
    have hexp_lt : γ / s < 1 := by
      by_contra! hge
      linarith [(Real.rpow_one K).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hK1.le hge)]
    exact ENNReal.ofReal_le_ofReal ((div_lt_one hs).mp hexp_lt).le
  · refine ofReal_le_growthIndex_of_forall_lt hs fun γ hγ hγs ↦
      ofReal_le_growthIndex hγ (hW.hasGrowthProp_iff_exists_eventually_le.mpr
        ⟨2, one_lt_two, (2 : ℝ) ^ (γ / s), ?_, ?_⟩)
    · simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two ((div_lt_one hs).mpr hγs)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [gevreyWeight_of_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two γ) ht),
        gevreyWeight_of_nonneg ht, Real.mul_rpow (Real.rpow_nonneg zero_le_two γ) ht,
        ← Real.rpow_mul zero_le_two, mul_one_div]

/-- For `s > 0`, `gevreyWeight s` is non-quasianalytic if and only if `1 < s`. -/
theorem isNonQuasianalyticWeightFun_gevreyWeight_iff {s : ℝ} (hs : 0 < s) :
    IsNonQuasianalyticWeightFun (gevreyWeight s) ↔ 1 < s := by
  rw [isNonQuasianalyticWeightFun_iff, integrableOn_Ici_iff_integrableOn_Ioi]
  have hcongr : IntegrableOn (fun t : ℝ ↦ gevreyWeight s t / t ^ 2) (Set.Ioi 1) ↔
      IntegrableOn (fun t : ℝ ↦ t ^ (1 / s - 2)) (Set.Ioi 1) :=
    integrableOn_congr_fun (fun t ht ↦ by
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [gevreyWeight_of_nonneg ht0.le, Real.rpow_sub ht0, Real.rpow_two]) measurableSet_Ioi
  rw [hcongr, integrableOn_Ioi_rpow_iff zero_lt_one]
  exact ⟨fun h ↦ (div_lt_one hs).mp (by linarith),
    fun h ↦ by have := (div_lt_one hs).mpr h; linarith⟩

/-- For `s > 0`, `gevreyWeight s` is quasianalytic if and only if `s ≤ 1`. -/
theorem isQuasianalyticWeightFun_gevreyWeight_iff {s : ℝ} (hs : 0 < s) :
    IsQuasianalyticWeightFun (gevreyWeight s) ↔ s ≤ 1 := by
  rw [isQuasianalyticWeightFun_iff, isNonQuasianalyticWeightFun_gevreyWeight_iff hs, not_lt]

/-- For `1 ≤ s`, `gevreyWeight s` is subadditive on `[0, +∞)`. -/
theorem isSubadditiveWeight_gevreyWeight {s : ℝ} (hs : 1 ≤ s) :
    IsSubadditiveWeight (gevreyWeight s) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hp_pos : 0 < 1 / s := one_div_pos.mpr hs0
  have hp_le : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs0.le
  have hunit : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ≤ x ^ (1 / s) := fun x hx0 hx1 ↦ by
    rcases eq_or_lt_of_le hx0 with rfl | hx_pos
    · rw [Real.zero_rpow hp_pos.ne']
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hp_le
  rw [isSubadditiveWeight_iff]; intro a ha b hb
  rw [gevreyWeight_of_nonneg (add_nonneg ha hb), gevreyWeight_of_nonneg ha,
    gevreyWeight_of_nonneg hb]
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
  · rw [show a = 0 by linarith, show b = 0 by linarith, add_zero,
      Real.zero_rpow hp_pos.ne', add_zero]
  · have h1 := (Real.div_rpow ha hab_pos.le (1 / s)) ▸ hunit (a / (a + b))
      (div_nonneg ha hab_pos.le) ((div_le_one hab_pos).mpr (by linarith))
    have h2 := (Real.div_rpow hb hab_pos.le (1 / s)) ▸ hunit (b / (a + b))
      (div_nonneg hb hab_pos.le) ((div_le_one hab_pos).mpr (by linarith))
    have hsum : (1 : ℝ) = a / (a + b) + b / (a + b) := by field_simp [hab_pos.ne']
    exact (one_le_div (Real.rpow_pos_of_pos hab_pos _)).mp
      (hsum.trans_le ((add_le_add h1 h2).trans_eq (add_div _ _ _).symm))

/-- For `1 ≤ s`, `gevreyWeight s` is almost subadditive. -/
theorem isAlmostSubadditive_gevreyWeight {s : ℝ} (hs : 1 ≤ s) :
    IsAlmostSubadditive (gevreyWeight s) :=
  (isSubadditiveWeight_gevreyWeight hs).isAlmostSubadditive
    fun _ ht ↦ (isWeightFun_gevreyWeight (zero_lt_one.trans_le hs)).nonneg ht

/-- For `1 < s`, `gevreyWeight s` satisfies the strong non-quasianalyticity condition `(ω_snq)`. -/
theorem hasStrongNonQuasianalytic_gevreyWeight {s : ℝ} (hs : 1 < s) :
    HasStrongNonQuasianalytic (gevreyWeight s) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  rwa [← (isWeightFun_gevreyWeight hs0).one_lt_growthIndex_iff_hasStrongNonQuasianalytic,
    growthIndex_gevreyWeight hs0, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff hs0]

/-- For `0 < s < 1`, no weight function equivalent to `gevreyWeight s` is almost subadditive. -/
theorem not_exists_isAlmostSubadditive_weightEquiv_gevreyWeight {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) :
    ¬ ∃ τ : ℝ → ℝ, IsWeightFun τ ∧ IsAlmostSubadditive τ ∧ WeightEquiv τ (gevreyWeight s) := by
  rintro ⟨τ, hτ, hasub, heq⟩
  have h1 : 1 ≤ growthIndex τ := hτ.one_le_growthIndex_of_isAlmostSubadditive hasub
  rw [heq.growthIndex_eq hτ (isWeightFun_gevreyWeight hs0), growthIndex_gevreyWeight hs0,
    ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff hs0.le] at h1; linarith

/-- For every `s > 0`, `gevreyWeight s` is equivalent to `assocWeightFun (gevreySeq s)` for the
Gevrey sequence `G^s_j = (j!)^s`. -/
theorem weightEquiv_gevreyWeight_assocWeightFun_gevreySeq {s : ℝ} (hs : 0 < s) :
    WeightEquiv (gevreyWeight s) (assocWeightFun (gevreySeq s)) := by
  have hLC : IsLCWeightSeq (gevreySeq s) := isLCWeightSeq_gevreySeq hs
  have hW_gev : IsWeightFun (gevreyWeight s) := isWeightFun_gevreyWeight hs
  have hW_assoc : IsWeightFun (assocWeightFun (gevreySeq s)) := hLC.isWeightFun_assocWeightFun
  have hlog_eq : ∀ {t : ℝ}, 0 < t → ∀ j : ℕ, Real.log (t ^ j / gevreySeq s j) =
      s * Real.log ((t ^ (1 / s)) ^ j / (j.factorial : ℝ)) := fun {t} ht j ↦ by
    have hu : 0 < t ^ (1 / s) := Real.rpow_pos_of_pos ht _
    have hfac : 0 < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    have hpow_t : t ^ j = ((t ^ (1 / s)) ^ j) ^ s := by
      rw [← Real.rpow_natCast t j, ← Real.rpow_natCast (t ^ (1 / s)) j, ← Real.rpow_mul ht.le,
        ← Real.rpow_mul ht.le, show 1 / s * (j : ℝ) * s = (j : ℝ) by field_simp [hs.ne']]
    rw [gevreySeq_apply, hpow_t, ← Real.div_rpow (pow_nonneg hu.le j) hfac.le,
      Real.log_rpow (div_pos (pow_pos hu j) hfac)]
  rw [weightEquiv_iff, weightDominates_iff, weightDominates_iff]
  refine ⟨IsBigO.of_bound s ?_, IsBigO.of_bound (2 * Real.exp 1 / s) ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (hW_assoc.nonneg ht.le), Real.norm_of_nonneg (hW_gev.nonneg ht.le),
      assocWeightFun_eq_assocWeight hLC.zero_eq ht.le, assocWeight_def,
      gevreyWeight_of_nonneg ht.le]
    refine ciSup_le fun j ↦ (hlog_eq ht j).trans_le (mul_le_mul_of_nonneg_left ?_ hs.le)
    have hu : 0 < t ^ (1 / s) := Real.rpow_pos_of_pos ht _
    exact (Real.log_le_log (div_pos (pow_pos hu j) (Nat.cast_pos.mpr (Nat.factorial_pos j)))
      (Real.pow_div_factorial_le_exp (t ^ (1 / s)) hu.le j)).trans_eq (Real.log_exp _)
  · have hev_u := (tendsto_rpow_atTop (one_div_pos.mpr hs)).eventually_ge_atTop (2 * Real.exp 1)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_u] with t ht hu_ge
    rw [Real.norm_of_nonneg (hW_gev.nonneg ht.le), Real.norm_of_nonneg (hW_assoc.nonneg ht.le),
      gevreyWeight_of_nonneg ht.le]
    set u : ℝ := t ^ (1 / s); have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hu_div2 : 2 ≤ u / Real.exp 1 := (le_div_iff₀ he_pos).mpr hu_ge
    let j : ℕ := ⌊u / Real.exp 1⌋₊
    have hej_le : Real.exp 1 * (j : ℝ) ≤ u := by
      have hj_le : (j : ℝ) ≤ u / Real.exp 1 := Nat.floor_le (by positivity)
      simpa [mul_div_cancel₀ _ he_pos.ne'] using mul_le_mul_of_nonneg_left hj_le he_pos.le
    have hpow_lb : (Real.exp 1) ^ j ≤ u ^ j / (j.factorial : ℝ) := by
      have hfac_le : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))]
      exact (mul_le_mul_of_nonneg_left hfac_le (pow_nonneg he_pos.le j)).trans
        (mul_pow (Real.exp 1) (j : ℝ) j ▸ pow_le_pow_left₀ (by positivity) hej_le j)
    have hlog_lb : (j : ℝ) ≤ Real.log (u ^ j / (j.factorial : ℝ)) := by
      simpa [Real.log_pow, Real.log_exp] using Real.log_le_log (pow_pos he_pos j) hpow_lb
    have hassoc_lb : s * (j : ℝ) ≤ assocWeightFun (gevreySeq s) t := by
      rw [assocWeightFun_eq_assocWeight hLC.zero_eq ht.le]
      exact (mul_le_mul_of_nonneg_left hlog_lb hs.le).trans
        ((hlog_eq ht j).symm.trans_le (hLC.isWeightSeq.le_assocWeight hLC.isProperWeight ht j))
    have hu_le_2ej : u ≤ 2 * Real.exp 1 * (j : ℝ) := by
      have hj_lt : u / Real.exp 1 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 := mul_le_mul_of_nonneg_left (by linarith : u / Real.exp 1 ≤ 2 * (j : ℝ)) he_pos.le
      rw [mul_div_cancel₀ _ he_pos.ne'] at h1; linarith
    have hmul := mul_le_mul_of_nonneg_left hassoc_lb
      (div_nonneg (mul_nonneg zero_le_two he_pos.le) hs.le)
    rw [← mul_assoc, div_mul_cancel₀ _ hs.ne'] at hmul; exact hu_le_2ej.trans hmul

/-- The logarithmic-power weight function `σ_s(t) = (max 0 (log t))^s`. -/
noncomputable def logPowerWeight (s : ℝ) (t : ℝ) : ℝ := (max 0 (Real.log t)) ^ s
theorem logPowerWeight_def (s t : ℝ) : logPowerWeight s t = (max 0 (Real.log t)) ^ s := rfl
@[simp, grind =]
theorem logPowerWeight_apply (s t : ℝ) : logPowerWeight s t = (max 0 (Real.log t)) ^ s := rfl

/-- For `s > 0`, `logPowerWeight s` vanishes on `[0, 1]`. -/
theorem isNormalizedWeightFun_logPowerWeight {s : ℝ} (hs : 0 < s) :
    IsNormalizedWeightFun (logPowerWeight s) := by
  rw [isNormalizedWeightFun_iff]; rintro t ⟨ht0, ht1⟩; rw [logPowerWeight_apply]
  rcases eq_or_lt_of_le ht0 with rfl | _
  · simp [Real.zero_rpow hs.ne']
  · rw [max_eq_left (Real.log_nonpos ht0 ht1), Real.zero_rpow hs.ne']

/-- For `s > 0`, `logPowerWeight s` is a weight function. -/
theorem isWeightFun_logPowerWeight {s : ℝ} (hs : 0 < s) : IsWeightFun (logPowerWeight s) := by
  refine (isWeightFun_iff _).mpr ⟨fun _ _ ↦ Real.rpow_nonneg (le_max_left 0 _) s,
    fun t₁ ht₁ t₂ _ ht₁₂ ↦ ?_, ((tendsto_rpow_atTop hs).comp Real.tendsto_log_atTop).congr' ?_⟩
  · rcases le_or_gt t₁ 1 with ht₁1 | ht₁1
    · rw [(isNormalizedWeightFun_iff _).mp (isNormalizedWeightFun_logPowerWeight hs) t₁ ⟨ht₁, ht₁1⟩]
      exact Real.rpow_nonneg (le_max_left 0 _) s
    · rw [logPowerWeight_apply, logPowerWeight_apply]
      exact Real.rpow_le_rpow (le_max_left 0 _)
        (max_le_max_left 0 (Real.log_le_log (zero_lt_one.trans ht₁1) ht₁₂)) hs.le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
    simp [logPowerWeight_apply, max_eq_right (Real.log_nonneg ht1)]

/-- For `s > 0`, the growth index of `logPowerWeight s` is `⊤`. -/
theorem growthIndex_logPowerWeight {s : ℝ} (hs : 0 < s) : growthIndex (logPowerWeight s) = ⊤ := by
  refine (isWeightFun_logPowerWeight hs).growthIndex_eq_top_of_exists_sq_bound
    ⟨(2 : ℝ) ^ s, Real.one_le_rpow one_le_two hs.le, fun t ht ↦ ?_⟩
  have hid : logPowerWeight s (t ^ 2) = (2 : ℝ) ^ s * logPowerWeight s t := by
    rcases le_or_gt t 1 with ht1 | ht1
    · have hN := (isNormalizedWeightFun_iff _).mp (isNormalizedWeightFun_logPowerWeight hs)
      rw [hN (t ^ 2) ⟨sq_nonneg t, by nlinarith⟩, hN t ⟨ht, ht1⟩, mul_zero]
    · have hlog_pos : 0 ≤ Real.log t := (Real.log_pos ht1).le
      rw [logPowerWeight_apply, logPowerWeight_apply, Real.log_pow, Nat.cast_ofNat,
        max_eq_right (mul_nonneg zero_le_two hlog_pos), max_eq_right hlog_pos,
        Real.mul_rpow zero_le_two hlog_pos]
  rw [hid]; linarith [Real.one_le_rpow one_le_two hs.le]

/-- For `1 < s`, `logPowerWeight s` is a BMT weight function. -/
theorem isBMTWeight_logPowerWeight {s : ℝ} (hs : 1 < s) : IsBMTWeight (logPowerWeight s) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hW : IsWeightFun (logPowerWeight s) := isWeightFun_logPowerWeight hs0
  have hN : IsNormalizedWeightFun (logPowerWeight s) := isNormalizedWeightFun_logPowerWeight hs0
  refine (isBMTWeight_iff _).mpr ⟨hW, ?_, hN.map_zero, ?_, ?_, ?_⟩
  · intro x hx
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
    · have hnhds : Set.Ico (0 : ℝ) 1 ∈ 𝓝[Set.Ici 0] (0 : ℝ) :=
        mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, zero_lt_one, fun y hy ↦ ⟨hy.2, hy.1⟩⟩
      refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const ?_ hN.map_zero
      filter_upwards [hnhds] with y hy using (isNormalizedWeightFun_iff _).mp hN y ⟨hy.1, hy.2.le⟩
    · exact ContinuousAt.continuousWithinAt <| (funext (logPowerWeight_apply s)).symm ▸
        ((Real.continuous_rpow_const hs0.le).continuousAt.comp
          (continuousAt_const.sup (Real.continuousAt_log hx_pos.ne')))
  · rw [← hW.growthIndex_pos_iff_hasOmega1, growthIndex_logPowerWeight hs0]
    exact ENNReal.zero_lt_top
  · rw [hasOmega3_iff, isLittleO_iff_tendsto']
    · refine (((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp Real.tendsto_log_atTop).congr'
        ?_).trans_eq (by simp)
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1
      have hlog : 0 < Real.log t := Real.log_pos ht1
      simp [logPowerWeight_apply, max_eq_right hlog.le, neg_sub, Real.rpow_sub hlog]
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht1 h0
      rw [logPowerWeight_apply, max_eq_right (Real.log_pos ht1).le] at h0
      exact absurd h0 (Real.rpow_pos_of_pos (Real.log_pos ht1) s).ne'
  · refine (hasOmega4_iff _).mpr ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [logPowerWeight_apply, Real.log_exp, smul_eq_mul]
    have hmax_conv : max 0 (a * x + b * y) ≤ a * max 0 x + b * max 0 y :=
      max_le (add_nonneg (mul_nonneg ha (le_max_left 0 x)) (mul_nonneg hb (le_max_left 0 y)))
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 x) ha)
          (mul_le_mul_of_nonneg_left (le_max_right 0 y) hb))
    have hstep := (convexOn_rpow hs.le).2 (le_max_left 0 x) (le_max_left 0 y) ha hb hab
    simp only [smul_eq_mul] at hstep
    exact (Real.rpow_le_rpow (le_max_left 0 _) hmax_conv hs0.le).trans hstep

/-! ### Quasianalytic specialization and generalized almost-subadditive families -/

/-- Every quasianalytic weight function `ω` satisfies `γ(ω) ≠ ⊤`. -/
theorem IsWeightFun.growthIndex_ne_top_of_isQuasianalyticWeightFun {ω : ℝ → ℝ}
    (hω : IsWeightFun ω) (hqa : IsQuasianalyticWeightFun ω) : growthIndex ω ≠ ⊤ :=
  ((hω.growthIndex_le_one_of_isQuasianalyticWeightFun hqa).trans_lt ENNReal.one_lt_top).ne

/-- For any quasianalytic weight function `ω`, `(0, 1) ⊆ abaninInterval ω`. -/
theorem IsWeightFun.Ioo_zero_one_subset_abaninInterval_of_isQuasianalyticWeightFun {ω : ℝ → ℝ}
    (hω : IsWeightFun ω) (hqa : IsQuasianalyticWeightFun ω) :
    Set.Ioo 0 1 ⊆ abaninInterval ω := fun a ha ↦
  mem_abaninInterval_iff.mpr ⟨ha.1,
    (mul_le_mul_of_nonneg_left (hω.growthIndex_le_one_of_isQuasianalyticWeightFun hqa)
      zero_le).trans_lt <| by
        rw [mul_one, ← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ha.2⟩

/-- For every quasianalytic weight function `ω`, `(0, 1) ⊆ abaninInterval ω` and `abaninInterval ω`
yields an uncountable pairwise non-equivalent family without almost subadditive equivalents. -/
theorem abanin_main_thm_of_isQuasianalyticWeightFun {ω : ℝ → ℝ} (hω : IsWeightFun ω)
    (hqa : IsQuasianalyticWeightFun ω) :
    Set.Ioo 0 1 ⊆ abaninInterval ω ∧ Uncountable (abaninInterval ω) ∧
      (∀ a ∈ abaninInterval ω, IsWeightFun (rpowWeight ω a) ∧
        (¬ ∃ σ : ℝ → ℝ, IsWeightFun σ ∧ WeightEquiv σ (rpowWeight ω a) ∧ IsAlmostSubadditive σ) ∧
        ¬ IsAlmostSubadditive (rpowWeight ω a)) ∧
      (∀ a₁ ∈ abaninInterval ω, ∀ a₂ ∈ abaninInterval ω,
        a₁ ≠ a₂ → ¬ WeightEquiv (rpowWeight ω a₁) (rpowWeight ω a₂)) := by
  obtain ⟨hunc, hfam, hne, -, -⟩ :=
    abanin_main_thm hω (hω.growthIndex_ne_top_of_isQuasianalyticWeightFun hqa)
  exact ⟨hω.Ioo_zero_one_subset_abaninInterval_of_isQuasianalyticWeightFun hqa, hunc,
    fun a ha ↦ ⟨(hfam a ha).1, (hfam a ha).2.2.1, (hfam a ha).2.2.2⟩, hne⟩

/-- Generalized parameter interval `ℐ_{q₀, ω}` for `IsAlmostSubadditiveFrom q₀`: `(0, +∞)` if
`q₀ ≤ 1 / 2` or `γ(ω) = 0`, and `(0, (log 2 / (log 2 + log q₀)) * γ(ω)⁻¹)` otherwise. -/
noncomputable def genAbaninInterval (q₀ : ℝ) (ω : ℝ → ℝ) : Set ℝ :=
  if q₀ ≤ 1 / 2 ∨ growthIndex ω = 0 then Set.Ioi 0
  else Set.Ioo 0 ((Real.log 2 / (Real.log 2 + Real.log q₀)) * (growthIndex ω).toReal⁻¹)
theorem genAbaninInterval_def (q₀ : ℝ) (ω : ℝ → ℝ) :
    genAbaninInterval q₀ ω =
      if q₀ ≤ 1 / 2 ∨ growthIndex ω = 0 then Set.Ioi 0
      else Set.Ioo 0 ((Real.log 2 / (Real.log 2 + Real.log q₀)) * (growthIndex ω).toReal⁻¹) := rfl

@[simp, grind =]
theorem genAbaninInterval_one (ω : ℝ → ℝ) : genAbaninInterval 1 ω = abaninInterval ω := by
  rw [genAbaninInterval_def, abaninInterval_def]
  have h1 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
  rw [if_congr (or_iff_right h1) rfl rfl]
  simp [Real.log_one, div_self (Real.log_pos one_lt_two).ne']

@[simp, grind =]
theorem mem_genAbaninInterval_iff {q₀ : ℝ} {ω : ℝ → ℝ} {a : ℝ} :
    a ∈ genAbaninInterval q₀ ω ↔ 0 < a ∧ (1 / 2 < q₀ → ENNReal.ofReal a * growthIndex ω <
      ENNReal.ofReal (Real.log 2 / (Real.log 2 + Real.log q₀))) := by
  rw [genAbaninInterval_def]; split_ifs with hcond
  · rcases hcond with hq | h0
    · simp only [Set.mem_Ioi, iff_self_and]; intro _ hlt; linarith
    · simp only [Set.mem_Ioi, h0, mul_zero, iff_self_and]
      exact fun _ hlt ↦ ENNReal.ofReal_pos.mpr (log_two_div_log_two_add_log_pos hlt)
  · push Not at hcond; obtain ⟨hq₀, h0⟩ := hcond
    have hc_pos := log_two_div_log_two_add_log_pos hq₀
    by_cases htop : growthIndex ω = ⊤
    · rw [htop, ENNReal.toReal_top, inv_zero, mul_zero, Set.mem_Ioo]
      refine ⟨fun ⟨ha1, ha2⟩ ↦ by linarith, fun ⟨ha1, ha2⟩ ↦ ?_⟩
      have hlt := ha2 hq₀
      rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha1).ne'] at hlt
      exact absurd hlt (not_lt.mpr le_top)
    · have hg_pos : 0 < (growthIndex ω).toReal := ENNReal.toReal_pos h0 htop
      rw [Set.mem_Ioo]; refine and_congr_right fun ha ↦ ?_
      rw [forall_prop_of_true hq₀, ← div_eq_mul_inv, lt_div_iff₀ hg_pos]
      conv_rhs =>
        rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul ha.le,
          ENNReal.ofReal_lt_ofReal_iff hc_pos]

/-- Whenever `γ(ω) ≠ ⊤`, `genAbaninInterval q₀ ω` is uncountable. -/
theorem uncountable_genAbaninInterval {q₀ : ℝ} {ω : ℝ → ℝ} (hfin : growthIndex ω ≠ ⊤) :
    Uncountable (genAbaninInterval q₀ ω) := by
  rw [genAbaninInterval_def]; split_ifs with hcond
  · exact uncountable_Ioi_zero
  · push Not at hcond
    exact uncountable_Ioo_real (mul_pos (log_two_div_log_two_add_log_pos hcond.1)
      (inv_pos.mpr (ENNReal.toReal_pos hcond.2 hfin)))

/-- For `γ(ω) ≠ ⊤`, `1 / 2 ≤ q₀`, and `a ∈ genAbaninInterval q₀ ω`, no weight function equivalent
to `rpowWeight ω a` satisfies `IsAlmostSubadditiveFrom q₀`. -/
theorem IsWeightFun.not_exists_weightEquiv_isAlmostSubadditiveFrom_rpowWeight {ω : ℝ → ℝ}
    {q₀ a : ℝ} (hω : IsWeightFun ω) (hfin : growthIndex ω ≠ ⊤) (hq₀ : 1 / 2 ≤ q₀)
    (ha : a ∈ genAbaninInterval q₀ ω) : ¬ ∃ σ : ℝ → ℝ, IsWeightFun σ ∧
      WeightEquiv σ (Ultradifferentiable.rpowWeight ω a) ∧ IsAlmostSubadditiveFrom q₀ σ := by
  rintro ⟨σ, hσ, heq, hasub⟩
  obtain ⟨ha_pos, ha_bound⟩ := mem_genAbaninInterval_iff.mp ha
  have heq_idx : growthIndex σ = ENNReal.ofReal a * growthIndex ω :=
    (heq.growthIndex_eq hσ (hω.rpowWeight ha_pos)).trans (hω.growthIndex_rpowWeight ha_pos)
  rcases eq_or_lt_of_le hq₀ with rfl | hq₀_lt
  · rw [hσ.growthIndex_eq_top_of_isAlmostSubadditiveFrom_half hasub] at heq_idx
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hfin)).ne heq_idx.symm
  · have hlb := hσ.ofReal_le_growthIndex_of_isAlmostSubadditiveFrom hq₀_lt hasub
    rw [heq_idx] at hlb; exact (ha_bound hq₀_lt).not_ge hlb

/-- Generalized power-substitution theorem for `IsAlmostSubadditiveFrom q₀`: for `γ(ω) ≠ ⊤` and
`q₀ ≥ 1 / 2`, `genAbaninInterval q₀ ω` is uncountable and indexes pairwise non-equivalent weights
`rpowWeight ω a` without `IsAlmostSubadditiveFrom q₀` equivalents, preserving BMT/normalization. -/
theorem gen_abanin_main_thm {ω : ℝ → ℝ} {q₀ : ℝ} (hω : IsWeightFun ω) (hfin : growthIndex ω ≠ ⊤)
    (hq₀ : 1 / 2 ≤ q₀) : Uncountable (genAbaninInterval q₀ ω) ∧
      (∀ a ∈ genAbaninInterval q₀ ω, IsWeightFun (rpowWeight ω a) ∧
        (¬ ∃ σ : ℝ → ℝ, IsWeightFun σ ∧ WeightEquiv σ (rpowWeight ω a) ∧
          IsAlmostSubadditiveFrom q₀ σ) ∧ ¬ IsAlmostSubadditiveFrom q₀ (rpowWeight ω a)) ∧
      (∀ a₁ ∈ genAbaninInterval q₀ ω, ∀ a₂ ∈ genAbaninInterval q₀ ω,
        a₁ ≠ a₂ → ¬ WeightEquiv (rpowWeight ω a₁) (rpowWeight ω a₂)) ∧
      (IsBMTWeight ω → ∀ a ∈ genAbaninInterval q₀ ω, IsBMTWeight (rpowWeight ω a)) ∧
      (IsNormalizedWeightFun ω →
        ∀ a ∈ genAbaninInterval q₀ ω, IsNormalizedWeightFun (rpowWeight ω a)) :=
  ⟨uncountable_genAbaninInterval hfin,
    fun a ha ↦ have ha_pos : 0 < a := (mem_genAbaninInterval_iff.mp ha).1
      ⟨hω.rpowWeight ha_pos,
        hω.not_exists_weightEquiv_isAlmostSubadditiveFrom_rpowWeight hfin hq₀ ha,
        fun hasub ↦ hω.not_exists_weightEquiv_isAlmostSubadditiveFrom_rpowWeight hfin hq₀ ha
          ⟨_, hω.rpowWeight ha_pos, WeightEquiv.refl _, hasub⟩⟩,
    fun _ ha₁ _ ha₂ hne ↦ hω.not_weightEquiv_rpowWeight hfin
      (mem_genAbaninInterval_iff.mp ha₁).1 (mem_genAbaninInterval_iff.mp ha₂).1 hne,
    fun hBMT _ ha ↦ hBMT.rpowWeight (mem_genAbaninInterval_iff.mp ha).1,
    fun hN _ ha ↦ hN.rpowWeight (mem_genAbaninInterval_iff.mp ha).1⟩

end

end Ultradifferentiable

end Papers.arxiv_2401_10933

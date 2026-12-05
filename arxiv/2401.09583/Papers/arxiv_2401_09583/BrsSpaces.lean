module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Konstantos, Pavlos Motakis,
   "Orthogonal factors of operators on the Rosenthal X, spaces and the
   Bourgain-Rosenthal-Schechtman Rωp space", arXiv:2401.09583, https://arxiv.org/abs/2401.09583,
   DOI: https://doi.org/10.1016/j.jfa.2024.110802. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.DistributionalIso.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.SetTheory.Cardinal.Aleph

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Disjoint Sums, Independent Sums, and Bourgain–Rosenthal–Schechtman `R_α^p` Spaces

This module formalizes the disjoint sum `(B ⊕ B)_p`, the independent sum `(∑_n B_n)_{Ind, p}`,
the distributional-isomorphism invariance of independent sums of independent copies, and the
transfinite recursive construction of the Bourgain–Rosenthal–Schechtman spaces `R_α^p` for
`α < ω₁`.

## Main declarations

* `Papers.arxiv_2401_09583.BRS.fairBoolMeasure`: the fair probability measure on `Bool`.
* `Papers.arxiv_2401_09583.BRS.disjointSumMap`, `Papers.arxiv_2401_09583.BRS.disjointSumSlice`,
  `Papers.arxiv_2401_09583.BRS.disjointSum`, `Papers.arxiv_2401_09583.BRS.isClosed_disjointSum`,
  `Papers.arxiv_2401_09583.BRS.const_one_mem_disjointSum`,
  `Papers.arxiv_2401_09583.BRS.disjointSumDistributionalIso`,
  `Papers.arxiv_2401_09583.BRS.disjointSum_isDistributionallyIsomorphic`:
  the disjoint sum `(B ⊕ B)_p` in `Lᵖ(μ ⊗ fairBoolMeasure)` and its properties.
* `Papers.arxiv_2401_09583.BRS.indepLiftCLM`, `Papers.arxiv_2401_09583.BRS.indepSum`,
  `Papers.arxiv_2401_09583.BRS.indepSumDistributionalIso`,
  `Papers.arxiv_2401_09583.BRS.indepSum_isDistributionallyIsomorphic`,
  `Papers.arxiv_2401_09583.BRS.indepSum_reIndex_distributionalIso`:
  the independent sum `(∑_n B_n)_{Ind, p}` in `Lᵖ(infinitePi μ)` and distributional isomorphism
  with independent distributional copies.
* `Papers.arxiv_2401_09583.BRS.BrsCarrier`, `Papers.arxiv_2401_09583.BRS.brsSpaceData`,
  `Papers.arxiv_2401_09583.BRS.brsOmega`, `Papers.arxiv_2401_09583.BRS.brsMeas`,
  `Papers.arxiv_2401_09583.BRS.brsMeasure`, `Papers.arxiv_2401_09583.BRS.brsLimitEquiv`,
  `Papers.arxiv_2401_09583.BRS.brsLimitIdx`,
  `Papers.arxiv_2401_09583.BRS.brsTransportSubmodule`,
  `Papers.arxiv_2401_09583.BRS.brsSubmodule`, `Papers.arxiv_2401_09583.BRS.brsSubmoduleZeroIso`,
  `Papers.arxiv_2401_09583.BRS.brsSubmoduleSuccIso`,
  `Papers.arxiv_2401_09583.BRS.brsSubmoduleLimitIso`,
  `Papers.arxiv_2401_09583.BRS.const_one_mem_brsSubmodule`,
  `Papers.arxiv_2401_09583.BRS.isClosed_brsSubmodule`:
  transfinite construction of the Bourgain–Rosenthal–Schechtman spaces `R_α^p` for `α < ω₁`.

## Source correspondence

Formalizes Section 4.2 of arXiv:2401.09583: Definition 4.3 (`\label{sum}`(a)–(b),
lines 625–648), Remark 4.4 (`\label{rem for ind sum}`, lines 650–651), and Definition 4.5
(`\label{defin of BRS Spaces}`, lines 655–664).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2401_09583.BRS

/-! ### Part 1: Fair measure on `Bool` and Disjoint Sum `(B ⊕ B)_p` -/

section DisjointSum

/-- The fair probability measure on `Bool` assigning mass `1 / 2` to each of `false` and `true`. -/
@[expose]
def fairBoolMeasure : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count

/-- Definitional unfolding of `fairBoolMeasure`. -/
theorem fairBoolMeasure_def : fairBoolMeasure = (1 / 2 : ℝ≥0∞) • Measure.count := rfl

@[simp]
theorem fairBoolMeasure_singleton (b : Bool) : fairBoolMeasure {b} = 1 / 2 := by
  simp [fairBoolMeasure]

/-- `fairBoolMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasure_fairBoolMeasure : IsProbabilityMeasure fairBoolMeasure := by
  refine ⟨?_⟩
  simp only [fairBoolMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat, ENNReal.div_eq_inv_mul,
    mul_one]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Decomposition of `fairBoolMeasure` as an average of Dirac masses. -/
theorem fairBoolMeasure_eq_add :
    fairBoolMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true := by
  have hcount : (Measure.count : Measure Bool) = Measure.dirac false + Measure.dirac true := by
    ext s _
    by_cases hf : false ∈ s <;> by_cases ht : true ∈ s
    · rw [show s = Set.univ from by ext b; cases b <;> simp [hf, ht], Measure.count_univ]; norm_num
    · rw [show s = {false} from by ext b; cases b <;> simp [hf, ht]]; simp
    · rw [show s = {true} from by ext b; cases b <;> simp [hf, ht]]; simp
    · rw [show s = ∅ from by ext b; cases b <;> simp [hf, ht]]; simp
  rw [fairBoolMeasure_def, hcount, smul_add]

/-- Decomposition of the product measure `μ.prod fairBoolMeasure` across the two Boolean fibers. -/
theorem prod_fairBoolMeasure_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] :
    μ.prod fairBoolMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.map (fun ω ↦ (ω, false)) μ +
        (1 / 2 : ℝ≥0∞) • Measure.map (fun ω ↦ (ω, true)) μ := by
  rw [fairBoolMeasure_eq_add, Measure.prod_add, Measure.prod_smul_right,
    Measure.prod_smul_right, Measure.prod_dirac, Measure.prod_dirac]

private lemma measurableEmbedding_prodMk_const {Ω : Type*} [MeasurableSpace Ω] (e : Bool) :
    MeasurableEmbedding (fun ω : Ω ↦ (ω, e)) where
  injective _ _ h := (Prod.ext_iff.mp h).1
  measurable := measurable_id.prodMk measurable_const
  measurableSet_image' s hs := by
    have heq : (fun ω : Ω ↦ (ω, e)) '' s = s ×ˢ {e} := by ext ⟨ω, b⟩; simp [eq_comm]
    rw [heq]; exact hs.prod (measurableSet_singleton e)

private lemma ae_iff_prod_fairBoolMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {P : Ω × Bool → Prop} :
    (∀ᵐ z ∂(μ.prod fairBoolMeasure), P z) ↔
      (∀ᵐ ω ∂μ, P (ω, false)) ∧ (∀ᵐ ω ∂μ, P (ω, true)) := by
  rw [prod_fairBoolMeasure_eq, ae_add_measure_iff]
  have hhalf : ∀ e : Bool,
      (∀ᵐ z ∂((1 / 2 : ℝ≥0∞) • Measure.map (fun ω ↦ (ω, e)) μ), P z) ↔ ∀ᵐ ω ∂μ, P (ω, e) := by
    intro e
    rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero,
      eq_false (show (1 / 2 : ℝ≥0∞) ≠ 0 by norm_num), false_or, ← ae_iff]
    exact (measurableEmbedding_prodMk_const e).ae_map_iff
  exact and_congr (hhalf false) (hhalf true)

private lemma aestronglyMeasurable_prod_fairBoolMeasure_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {f : Ω × Bool → ℝ} :
    AEStronglyMeasurable f (μ.prod fairBoolMeasure) ↔
      AEStronglyMeasurable (fun ω ↦ f (ω, false)) μ ∧
        AEStronglyMeasurable (fun ω ↦ f (ω, true)) μ := by
  constructor
  · intro hf
    obtain ⟨g, hg_sm, hfg⟩ := hf
    have hfg' := ae_iff_prod_fairBoolMeasure.mp hfg
    refine ⟨⟨fun ω ↦ g (ω, false),
        hg_sm.comp_measurable (measurableEmbedding_prodMk_const false).measurable, hfg'.1⟩,
      ⟨fun ω ↦ g (ω, true),
        hg_sm.comp_measurable (measurableEmbedding_prodMk_const true).measurable, hfg'.2⟩⟩
  · rintro ⟨⟨g₀, hg₀, h₀⟩, ⟨g₁, hg₁, h₁⟩⟩
    refine ⟨fun z ↦ if z.2 then g₁ z.1 else g₀ z.1, ?_, ?_⟩
    · exact (hg₁.comp_measurable measurable_fst).ite
        (measurable_snd (measurableSet_singleton true)) (hg₀.comp_measurable measurable_fst)
    · exact ae_iff_prod_fairBoolMeasure.mpr ⟨h₀, h₁⟩

private lemma eLpNorm_map_prodMk_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℝ≥0∞) (f : Ω × Bool → ℝ) (e : Bool)
    (hfe : AEStronglyMeasurable (fun ω ↦ f (ω, e)) μ) :
    eLpNorm f p (Measure.map (fun ω ↦ (ω, e)) μ) = eLpNorm (fun ω ↦ f (ω, e)) p μ := by
  obtain ⟨g, hg_sm, hfg⟩ := hfe
  have hm := measurableEmbedding_prodMk_const (Ω := Ω) e
  have hf_ae : f =ᵐ[Measure.map (fun ω ↦ (ω, e)) μ] fun z ↦ g z.1 :=
    hm.ae_map_iff.mpr hfg
  calc eLpNorm f p (Measure.map (fun ω ↦ (ω, e)) μ)
      = eLpNorm (fun z : Ω × Bool ↦ g z.1) p (Measure.map (fun ω ↦ (ω, e)) μ) :=
        eLpNorm_congr_ae hf_ae
    _ = eLpNorm g p μ := by
        simpa [Function.comp_def] using
          eLpNorm_map_measure (hg_sm.comp_measurable measurable_fst).aestronglyMeasurable
            hm.measurable.aemeasurable
    _ = eLpNorm (fun ω ↦ f (ω, e)) p μ := eLpNorm_congr_ae hfg.symm

private lemma eLpNorm_prod_fairBoolMeasure_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SFinite μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Ω × Bool → ℝ) :
    eLpNorm f p (μ.prod fairBoolMeasure) ≤
      max (eLpNorm (fun ω ↦ f (ω, false)) p μ) (eLpNorm (fun ω ↦ f (ω, true)) p μ) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  by_cases hf : AEStronglyMeasurable f (μ.prod fairBoolMeasure)
  · have hf01 := aestronglyMeasurable_prod_fairBoolMeasure_iff.mp hf
    by_cases hp : p = ∞
    · subst hp
      rw [eLpNorm_exponent_top hf, eLpNorm_exponent_top hf01.1, eLpNorm_exponent_top hf01.2,
        prod_fairBoolMeasure_eq, eLpNormEssSup_add_measure]
      have hsm : ∀ e : Bool, AEStronglyMeasurable (fun ω ↦ f (ω, e)) μ →
          eLpNormEssSup f ((1 / 2 : ℝ≥0∞) • Measure.map (fun ω ↦ (ω, e)) μ) =
            eLpNormEssSup (fun ω ↦ f (ω, e)) μ := fun e hfe ↦ by
        have hle : (1 / 2 : ℝ≥0∞) • Measure.map (fun ω ↦ (ω, e)) μ ≤ μ.prod fairBoolMeasure := by
          rw [prod_fairBoolMeasure_eq]
          cases e
          · exact Measure.le_add_right le_rfl
          · exact Measure.le_add_left le_rfl
        rw [← eLpNorm_exponent_top (hf.mono_measure hle), eLpNorm_smul_measure_of_ne_zero
          (by norm_num), show (1 / (∞ : ℝ≥0∞)).toReal = 0 by simp, ENNReal.rpow_zero, one_smul,
          eLpNorm_map_prodMk_const μ ∞ f e hfe, eLpNorm_exponent_top hfe]
      rw [hsm false hf01.1, hsm true hf01.2]
    · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf01.1,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf01.2]
      obtain ⟨g, hg_sm, hfg⟩ := hf
      have hfg' := ae_iff_prod_fairBoolMeasure.mp hfg
      have hm_g : Measurable fun z : Ω × Bool ↦ ‖g z‖ₑ ^ p.toReal := hg_sm.eNorm.pow_const p.toReal
      have hlin : ∫⁻ z, ‖f z‖ₑ ^ p.toReal ∂(μ.prod fairBoolMeasure) =
          (1 / 2 : ℝ≥0∞) * ∫⁻ ω, ‖f (ω, false)‖ₑ ^ p.toReal ∂μ +
            (1 / 2 : ℝ≥0∞) * ∫⁻ ω, ‖f (ω, true)‖ₑ ^ p.toReal ∂μ := by
        calc ∫⁻ z, ‖f z‖ₑ ^ p.toReal ∂(μ.prod fairBoolMeasure)
            = ∫⁻ z, ‖g z‖ₑ ^ p.toReal ∂(μ.prod fairBoolMeasure) :=
              lintegral_congr_ae (hfg.mono fun z hz ↦ by simp [hz])
          _ = (1 / 2 : ℝ≥0∞) * ∫⁻ z, ‖g z‖ₑ ^ p.toReal ∂Measure.map (fun ω ↦ (ω, false)) μ +
                (1 / 2 : ℝ≥0∞) * ∫⁻ z, ‖g z‖ₑ ^ p.toReal ∂Measure.map (fun ω ↦ (ω, true)) μ := by
              rw [prod_fairBoolMeasure_eq, lintegral_add_measure, lintegral_smul_measure,
                lintegral_smul_measure]; rfl
          _ = (1 / 2 : ℝ≥0∞) * ∫⁻ ω, ‖g (ω, false)‖ₑ ^ p.toReal ∂μ +
                (1 / 2 : ℝ≥0∞) * ∫⁻ ω, ‖g (ω, true)‖ₑ ^ p.toReal ∂μ := by
              rw [lintegral_map hm_g (measurableEmbedding_prodMk_const false).measurable,
                lintegral_map hm_g (measurableEmbedding_prodMk_const true).measurable]
          _ = (1 / 2 : ℝ≥0∞) * ∫⁻ ω, ‖f (ω, false)‖ₑ ^ p.toReal ∂μ +
                (1 / 2 : ℝ≥0∞) * ∫⁻ ω, ‖f (ω, true)‖ₑ ^ p.toReal ∂μ := by
              congr 2
              · exact lintegral_congr_ae (hfg'.1.mono fun ω hω ↦ by simp [hω])
              · exact lintegral_congr_ae (hfg'.2.mono fun ω hω ↦ by simp [hω])
      rw [hlin]
      set A := ∫⁻ ω, ‖f (ω, false)‖ₑ ^ p.toReal ∂μ
      set B := ∫⁻ ω, ‖f (ω, true)‖ₑ ^ p.toReal ∂μ
      have hpow_nonneg : 0 ≤ 1 / p.toReal := div_nonneg zero_le_one ENNReal.toReal_nonneg
      have hAB : (1 / 2 : ℝ≥0∞) * A + (1 / 2 : ℝ≥0∞) * B ≤ max A B := by
        calc (1 / 2 : ℝ≥0∞) * A + (1 / 2 : ℝ≥0∞) * B
            ≤ (1 / 2 : ℝ≥0∞) * max A B + (1 / 2 : ℝ≥0∞) * max A B := by gcongr <;> simp
          _ = ((1 / 2 : ℝ≥0∞) + 1 / 2) * max A B := (add_mul _ _ _).symm
          _ = max A B := by rw [ENNReal.add_halves, one_mul]
      calc ((1 / 2 : ℝ≥0∞) * A + (1 / 2 : ℝ≥0∞) * B) ^ (1 / p.toReal)
          ≤ (max A B) ^ (1 / p.toReal) := ENNReal.rpow_le_rpow hAB hpow_nonneg
        _ = max (A ^ (1 / p.toReal)) (B ^ (1 / p.toReal)) :=
            Monotone.map_max (fun _ _ h ↦ ENNReal.rpow_le_rpow h hpow_nonneg)
  · by_cases hf0 : AEStronglyMeasurable (fun ω ↦ f (ω, false)) μ
    · have hf1 : ¬ AEStronglyMeasurable (fun ω ↦ f (ω, true)) μ :=
        fun h1 ↦ hf (aestronglyMeasurable_prod_fairBoolMeasure_iff.mpr ⟨hf0, h1⟩)
      rw [eLpNorm_of_not_aestronglyMeasurable hf1, max_top_right]; exact le_top
    · rw [eLpNorm_of_not_aestronglyMeasurable hf0, max_top_left]; exact le_top

private lemma eLpNorm_slice_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (p : ℝ≥0∞) (f : Lp ℝ p (μ.prod fairBoolMeasure)) (e : Bool) :
    eLpNorm (fun ω ↦ (f : Ω × Bool → ℝ) (ω, e)) p μ ≤
      (2 : ℝ≥0∞) ^ (1 / p).toReal * eLpNorm (f : Ω × Bool → ℝ) p (μ.prod fairBoolMeasure) := by
  have hfe : AEStronglyMeasurable (fun ω ↦ (f : Ω × Bool → ℝ) (ω, e)) μ := by
    have hf := aestronglyMeasurable_prod_fairBoolMeasure_iff.mp (Lp.aestronglyMeasurable f)
    cases e; exacts [hf.1, hf.2]
  have hle : (1 / 2 : ℝ≥0∞) • Measure.map (fun ω ↦ (ω, e)) μ ≤ μ.prod fairBoolMeasure := by
    rw [prod_fairBoolMeasure_eq]
    cases e; exacts [Measure.le_add_right le_rfl, Measure.le_add_left le_rfl]
  have h1 : (1 / 2 : ℝ≥0∞) ^ (1 / p).toReal * eLpNorm (fun ω ↦ (f : Ω × Bool → ℝ) (ω, e)) p μ ≤
      eLpNorm (f : Ω × Bool → ℝ) p (μ.prod fairBoolMeasure) := by
    calc (1 / 2 : ℝ≥0∞) ^ (1 / p).toReal * eLpNorm (fun ω ↦ (f : Ω × Bool → ℝ) (ω, e)) p μ
        = (1 / 2 : ℝ≥0∞) ^ (1 / p).toReal •
            eLpNorm (f : Ω × Bool → ℝ) p (Measure.map (fun ω ↦ (ω, e)) μ) := by
          rw [eLpNorm_map_prodMk_const μ p f e hfe, smul_eq_mul]
      _ = eLpNorm (f : Ω × Bool → ℝ) p ((1 / 2 : ℝ≥0∞) • Measure.map (fun ω ↦ (ω, e)) μ) :=
          (eLpNorm_smul_measure_of_ne_zero (by norm_num) _ p _).symm
      _ ≤ eLpNorm (f : Ω × Bool → ℝ) p (μ.prod fairBoolMeasure) :=
          eLpNorm_mono_measure _ hle
  have h2half : (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 := by
    rw [ENNReal.div_eq_inv_mul, mul_one, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  calc eLpNorm (fun ω ↦ (f : Ω × Bool → ℝ) (ω, e)) p μ
      = ((2 : ℝ≥0∞) ^ (1 / p).toReal * (1 / 2 : ℝ≥0∞) ^ (1 / p).toReal) *
          eLpNorm (fun ω ↦ (f : Ω × Bool → ℝ) (ω, e)) p μ := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, h2half,
          ENNReal.one_rpow, one_mul]
    _ = (2 : ℝ≥0∞) ^ (1 / p).toReal *
          ((1 / 2 : ℝ≥0∞) ^ (1 / p).toReal * eLpNorm (fun ω ↦ (f : Ω × Bool → ℝ) (ω, e)) p μ) :=
        mul_assoc _ _ _
    _ ≤ (2 : ℝ≥0∞) ^ (1 / p).toReal * eLpNorm (f : Ω × Bool → ℝ) p (μ.prod fairBoolMeasure) := by
        gcongr

private lemma disjointSumRaw_memLp (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (b : Lp ℝ p μ × Lp ℝ p μ) :
    MemLp (fun z : Ω × Bool ↦ if z.2 then (b.2 : Ω → ℝ) z.1 else (b.1 : Ω → ℝ) z.1) p
      (μ.prod fairBoolMeasure) :=
  memLp_iff.mpr ((eLpNorm_prod_fairBoolMeasure_le μ p _).trans_lt
    (max_lt (Lp.eLpNorm_lt_top b.1) (Lp.eLpNorm_lt_top b.2)))

private def disjointSumRaw (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (b : Lp ℝ p μ × Lp ℝ p μ) :
    Lp ℝ p (μ.prod fairBoolMeasure) :=
  (disjointSumRaw_memLp p μ b).toLp _

private lemma coeFn_disjointSumRaw (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (b : Lp ℝ p μ × Lp ℝ p μ) :
    (disjointSumRaw p μ b : Ω × Bool → ℝ) =ᵐ[μ.prod fairBoolMeasure]
      fun z ↦ if z.2 then (b.2 : Ω → ℝ) z.1 else (b.1 : Ω → ℝ) z.1 :=
  MemLp.coeFn_toLp (disjointSumRaw_memLp p μ b)

/-- The canonical continuous linear map `Lp ℝ p μ × Lp ℝ p μ →L[ℝ] Lp ℝ p (μ.prod fairBoolMeasure)`
sending `(b₀, b₁)` to `(ω, e) ↦ if e then b₁ ω else b₀ ω`. -/
def disjointSumMap (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    Lp ℝ p μ × Lp ℝ p μ →L[ℝ] Lp ℝ p (μ.prod fairBoolMeasure) :=
  LinearMap.mkContinuous
    { toFun := disjointSumRaw p μ
      map_add' := fun a b ↦ Lp.ext (by
        have hboth : ∀ᵐ z ∂(μ.prod fairBoolMeasure),
            (if z.2 then ((a.2 + b.2 : Lp ℝ p μ) : Ω → ℝ) z.1
              else ((a.1 + b.1 : Lp ℝ p μ) : Ω → ℝ) z.1) =
            (if z.2 then (a.2 : Ω → ℝ) z.1 + (b.2 : Ω → ℝ) z.1
              else (a.1 : Ω → ℝ) z.1 + (b.1 : Ω → ℝ) z.1) :=
          ae_iff_prod_fairBoolMeasure.mpr ⟨Lp.coeFn_add a.1 b.1, Lp.coeFn_add a.2 b.2⟩
        filter_upwards [coeFn_disjointSumRaw p μ (a + b), coeFn_disjointSumRaw p μ a,
          coeFn_disjointSumRaw p μ b,
          Lp.coeFn_add (disjointSumRaw p μ a) (disjointSumRaw p μ b), hboth]
          with z h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3]
        cases hz : z.2 <;> simpa [hz] using h5)
      map_smul' := fun c a ↦ Lp.ext (by
        have hboth : ∀ᵐ z ∂(μ.prod fairBoolMeasure),
            (if z.2 then ((c • a.2 : Lp ℝ p μ) : Ω → ℝ) z.1
              else ((c • a.1 : Lp ℝ p μ) : Ω → ℝ) z.1) =
            (if z.2 then c * (a.2 : Ω → ℝ) z.1 else c * (a.1 : Ω → ℝ) z.1) :=
          ae_iff_prod_fairBoolMeasure.mpr ⟨Lp.coeFn_smul c a.1, Lp.coeFn_smul c a.2⟩
        filter_upwards [coeFn_disjointSumRaw p μ (c • a), coeFn_disjointSumRaw p μ a,
          Lp.coeFn_smul c (disjointSumRaw p μ a), hboth] with z h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2]
        cases hz : z.2 <;> simpa [hz] using h4) }
    1
    (fun b ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      change ‖disjointSumRaw p μ b‖ ≤ max ‖b.1‖ ‖b.2‖
      dsimp only [disjointSumRaw]
      rw [Lp.norm_toLp, Lp.norm_def, Lp.norm_def,
        ← ENNReal.toReal_max (Lp.eLpNorm_ne_top b.1) (Lp.eLpNorm_ne_top b.2)]
      exact ENNReal.toReal_mono (max_lt (Lp.eLpNorm_lt_top b.1) (Lp.eLpNorm_lt_top b.2)).ne
        (eLpNorm_prod_fairBoolMeasure_le μ p _))

/-- Almost-everywhere evaluation formula for `disjointSumMap`. -/
theorem coeFn_disjointSumMap (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (b : Lp ℝ p μ × Lp ℝ p μ) :
    (disjointSumMap p μ b : Ω × Bool → ℝ) =ᵐ[μ.prod fairBoolMeasure]
      fun z ↦ if z.2 then (b.2 : Ω → ℝ) z.1 else (b.1 : Ω → ℝ) z.1 :=
  coeFn_disjointSumRaw p μ b

/-- Operator norm bound `‖disjointSumMap p μ‖ ≤ 1`. -/
theorem norm_disjointSumMap_opNorm_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] : ‖disjointSumMap p μ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Norm bound `‖disjointSumMap p μ (b₀, b₁)‖ ≤ max ‖b₀‖ ‖b₁‖`. -/
theorem norm_disjointSumMap_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (b : Lp ℝ p μ × Lp ℝ p μ) :
    ‖disjointSumMap p μ b‖ ≤ ‖b‖ :=
  ((disjointSumMap p μ).le_opNorm b).trans
    (mul_le_of_le_one_left (norm_nonneg b) (norm_disjointSumMap_opNorm_le p μ))

private lemma disjointSumSliceRaw_memLp (p : ℝ≥0∞) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (e : Bool) (f : Lp ℝ p (μ.prod fairBoolMeasure)) :
    MemLp (fun ω ↦ (f : Ω × Bool → ℝ) (ω, e)) p μ :=
  memLp_iff.mpr ((eLpNorm_slice_le μ p f e).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (by norm_num))
      (Lp.eLpNorm_lt_top f)))

private def disjointSumSliceRaw (p : ℝ≥0∞) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (e : Bool) (f : Lp ℝ p (μ.prod fairBoolMeasure)) : Lp ℝ p μ :=
  (disjointSumSliceRaw_memLp p μ e f).toLp _

private lemma coeFn_disjointSumSliceRaw (p : ℝ≥0∞) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] (e : Bool)
    (f : Lp ℝ p (μ.prod fairBoolMeasure)) :
    (disjointSumSliceRaw p μ e f : Ω → ℝ) =ᵐ[μ] fun ω ↦ (f : Ω × Bool → ℝ) (ω, e) :=
  MemLp.coeFn_toLp (disjointSumSliceRaw_memLp p μ e f)

/-- Continuous slice projection `Lp ℝ p (μ.prod fairBoolMeasure) →L[ℝ] Lp ℝ p μ` evaluating at
a Boolean coordinate `e : Bool`. -/
def disjointSumSlice (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (e : Bool) : Lp ℝ p (μ.prod fairBoolMeasure) →L[ℝ] Lp ℝ p μ :=
  LinearMap.mkContinuous
    { toFun := disjointSumSliceRaw p μ e
      map_add' := fun f g ↦ Lp.ext (by
        have hfg := ae_iff_prod_fairBoolMeasure.mp (Lp.coeFn_add f g)
        have hfg_e : ∀ᵐ ω ∂μ, ((f + g : Lp ℝ p (μ.prod fairBoolMeasure)) : Ω × Bool → ℝ) (ω, e) =
            (f : Ω × Bool → ℝ) (ω, e) + (g : Ω × Bool → ℝ) (ω, e) := by
          cases e; exacts [hfg.1, hfg.2]
        filter_upwards [coeFn_disjointSumSliceRaw p μ e (f + g),
          coeFn_disjointSumSliceRaw p μ e f, coeFn_disjointSumSliceRaw p μ e g,
          Lp.coeFn_add (disjointSumSliceRaw p μ e f) (disjointSumSliceRaw p μ e g), hfg_e]
          with ω h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3]; exact h5)
      map_smul' := fun c f ↦ Lp.ext (by
        have hcf := ae_iff_prod_fairBoolMeasure.mp (Lp.coeFn_smul c f)
        have hcf_e : ∀ᵐ ω ∂μ, ((c • f : Lp ℝ p (μ.prod fairBoolMeasure)) : Ω × Bool → ℝ) (ω, e) =
            c * (f : Ω × Bool → ℝ) (ω, e) := by
          cases e; exacts [hcf.1, hcf.2]
        filter_upwards [coeFn_disjointSumSliceRaw p μ e (c • f),
          coeFn_disjointSumSliceRaw p μ e f,
          Lp.coeFn_smul c (disjointSumSliceRaw p μ e f), hcf_e] with ω h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2]; exact h4) }
    2
    (fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      change ‖disjointSumSliceRaw p μ e f‖ ≤ 2 * ‖f‖
      dsimp only [disjointSumSliceRaw]
      rw [Lp.norm_toLp, Lp.norm_def]
      have hmul_ne : ((2 : ℝ≥0∞) ^ (1 / p).toReal *
          eLpNorm (f : Ω × Bool → ℝ) p (μ.prod fairBoolMeasure)) ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (by norm_num)).ne
          (Lp.eLpNorm_ne_top f)
      have h1 : (eLpNorm (fun ω ↦ (f : Ω × Bool → ℝ) (ω, e)) p μ).toReal ≤
          ((2 : ℝ≥0∞) ^ (1 / p).toReal).toReal *
            (eLpNorm (f : Ω × Bool → ℝ) p (μ.prod fairBoolMeasure)).toReal := by
        rw [← ENNReal.toReal_mul]
        exact ENNReal.toReal_mono hmul_ne (eLpNorm_slice_le μ p f e)
      have h2le : ((2 : ℝ≥0∞) ^ (1 / p).toReal).toReal ≤ 2 := by
        rw [← ENNReal.toReal_ofNat (n := 2)]
        refine ENNReal.toReal_mono (by norm_num) ?_
        have hle1 : (1 / p).toReal ≤ 1 := by
          have : 1 / p ≤ 1 := ENNReal.div_le_of_le_mul (by simpa using (Fact.out : 1 ≤ p))
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top this
        calc (2 : ℝ≥0∞) ^ (1 / p).toReal ≤ (2 : ℝ≥0∞) ^ (1 : ℝ) :=
              ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hle1
          _ = 2 := ENNReal.rpow_one 2
      exact h1.trans (mul_le_mul_of_nonneg_right h2le ENNReal.toReal_nonneg))

/-- Almost-everywhere evaluation formula for `disjointSumSlice`. -/
theorem coeFn_disjointSumSlice (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (e : Bool) (f : Lp ℝ p (μ.prod fairBoolMeasure)) :
    (disjointSumSlice p μ e f : Ω → ℝ) =ᵐ[μ] fun ω ↦ (f : Ω × Bool → ℝ) (ω, e) :=
  coeFn_disjointSumSliceRaw p μ e f

@[simp]
theorem disjointSumSlice_disjointSumMap_false (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (b : Lp ℝ p μ × Lp ℝ p μ) :
    disjointSumSlice p μ false (disjointSumMap p μ b) = b.1 := by
  refine Lp.ext ?_
  have h1 := coeFn_disjointSumSlice p μ false (disjointSumMap p μ b)
  have h2 := (ae_iff_prod_fairBoolMeasure.mp (coeFn_disjointSumMap p μ b)).1
  filter_upwards [h1, h2] with ω ha hb; exact ha.trans (by simpa using hb)

@[simp]
theorem disjointSumSlice_disjointSumMap_true (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (b : Lp ℝ p μ × Lp ℝ p μ) :
    disjointSumSlice p μ true (disjointSumMap p μ b) = b.2 := by
  refine Lp.ext ?_
  have h1 := coeFn_disjointSumSlice p μ true (disjointSumMap p μ b)
  have h2 := (ae_iff_prod_fairBoolMeasure.mp (coeFn_disjointSumMap p μ b)).2
  filter_upwards [h1, h2] with ω ha hb; exact ha.trans (by simpa using hb)

@[simp]
theorem disjointSumMap_slices (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Lp ℝ p (μ.prod fairBoolMeasure)) :
    disjointSumMap p μ (disjointSumSlice p μ false f, disjointSumSlice p μ true f) = f := by
  refine Lp.ext ?_
  refine (coeFn_disjointSumMap p μ _).trans ?_
  refine ae_iff_prod_fairBoolMeasure.mpr ⟨?_, ?_⟩
  · filter_upwards [coeFn_disjointSumSlice p μ false f] with ω hω; simpa using hω
  · filter_upwards [coeFn_disjointSumSlice p μ true f] with ω hω; simpa using hω

/-- `disjointSumMap` is injective. -/
theorem disjointSumMap_injective (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] : Function.Injective (disjointSumMap p μ) := by
  intro a b hab
  ext1
  · simpa using congrArg (disjointSumSlice p μ false) hab
  · simpa using congrArg (disjointSumSlice p μ true) hab

/-- `disjointSumMap` maps `(1, 1)` to the constant function `1`. -/
theorem disjointSumMap_const_one (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] :
    disjointSumMap p μ ((memLp_const (1 : ℝ)).toLp (fun _ : Ω ↦ (1 : ℝ)),
      (memLp_const (1 : ℝ)).toLp (fun _ : Ω ↦ (1 : ℝ))) =
      (memLp_const (1 : ℝ)).toLp (fun _ : Ω × Bool ↦ (1 : ℝ)) := by
  refine Lp.ext ?_
  let oneΩ : Lp ℝ p μ := (memLp_const (1 : ℝ)).toLp (fun _ : Ω ↦ (1 : ℝ))
  have h1Ω : ∀ᵐ ω ∂μ, (oneΩ : Ω → ℝ) ω = 1 :=
    (memLp_const (1 : ℝ) (μ := μ) (p := p)).coeFn_toLp
  have hboth : ∀ᵐ z ∂(μ.prod fairBoolMeasure), (oneΩ : Ω → ℝ) z.1 = 1 :=
    ae_iff_prod_fairBoolMeasure.mpr ⟨h1Ω, h1Ω⟩
  filter_upwards [coeFn_disjointSumMap p μ (oneΩ, oneΩ), hboth,
    (memLp_const (1 : ℝ) (μ := μ.prod fairBoolMeasure) (p := p)).coeFn_toLp] with z h1 h2 h3
  rw [h1, h3]; cases hzb : z.2 <;> simpa [hzb] using h2

/-- The disjoint sum `(B ⊕ B)_p` of a subspace `B ≤ Lp ℝ p μ` inside
`Lp ℝ p (μ.prod fairBoolMeasure)`. -/
@[expose]
def disjointSum (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (B : Submodule ℝ (Lp ℝ p μ)) :
    Submodule ℝ (Lp ℝ p (μ.prod fairBoolMeasure)) :=
  Submodule.map (disjointSumMap p μ).toLinearMap (B.prod B)

/-- Definitional unfolding of `disjointSum` as a submodule image. -/
theorem disjointSum_eq_map (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (B : Submodule ℝ (Lp ℝ p μ)) :
    disjointSum p μ B = Submodule.map (disjointSumMap p μ).toLinearMap (B.prod B) := rfl

@[simp, grind =]
theorem mem_disjointSum_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (B : Submodule ℝ (Lp ℝ p μ))
    {f : Lp ℝ p (μ.prod fairBoolMeasure)} :
    f ∈ disjointSum p μ B ↔ ∃ b₀ ∈ B, ∃ b₁ ∈ B, f = disjointSumMap p μ (b₀, b₁) := by
  simp only [disjointSum_eq_map, Submodule.mem_map, Submodule.mem_prod, Prod.exists]
  exact ⟨fun ⟨b₀, b₁, ⟨h₀, h₁⟩, h⟩ ↦ ⟨b₀, h₀, b₁, h₁, h.symm⟩,
    fun ⟨b₀, h₀, b₁, h₁, h⟩ ↦ ⟨b₀, b₁, ⟨h₀, h₁⟩, h.symm⟩⟩

/-- Almost-everywhere membership characterization for `disjointSum`. -/
theorem mem_disjointSum_iff_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (B : Submodule ℝ (Lp ℝ p μ))
    {f : Lp ℝ p (μ.prod fairBoolMeasure)} :
    f ∈ disjointSum p μ B ↔
      ∃ b₀ ∈ B, ∃ b₁ ∈ B,
        (f : Ω × Bool → ℝ) =ᵐ[μ.prod fairBoolMeasure]
          fun z ↦ if z.2 then (b₁ : Ω → ℝ) z.1 else (b₀ : Ω → ℝ) z.1 := by
  rw [mem_disjointSum_iff]
  refine ⟨fun ⟨b₀, h₀, b₁, h₁, hf⟩ ↦ ⟨b₀, h₀, b₁, h₁, hf ▸ coeFn_disjointSumMap p μ (b₀, b₁)⟩,
    fun ⟨b₀, h₀, b₁, h₁, hae⟩ ↦ ⟨b₀, h₀, b₁, h₁,
      Lp.ext (hae.trans (coeFn_disjointSumMap p μ (b₀, b₁)).symm)⟩⟩

/-- Fiber-slice membership characterization for `disjointSum`. -/
theorem mem_disjointSum_iff_slices (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (B : Submodule ℝ (Lp ℝ p μ))
    {f : Lp ℝ p (μ.prod fairBoolMeasure)} :
    f ∈ disjointSum p μ B ↔
      disjointSumSlice p μ false f ∈ B ∧ disjointSumSlice p μ true f ∈ B := by
  constructor
  · rw [mem_disjointSum_iff]
    rintro ⟨b₀, h₀, b₁, h₁, rfl⟩
    simpa using ⟨h₀, h₁⟩
  · rintro ⟨h₀, h₁⟩
    rw [mem_disjointSum_iff]
    exact ⟨disjointSumSlice p μ false f, h₀, disjointSumSlice p μ true f, h₁,
      (disjointSumMap_slices p μ f).symm⟩

/-- Every pair `(b₀, b₁)` with `b₀, b₁ ∈ B` maps into `disjointSum p μ B`. -/
theorem disjointSumMap_mem_disjointSum (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {B : Submodule ℝ (Lp ℝ p μ)}
    {b₀ b₁ : Lp ℝ p μ} (hb₀ : b₀ ∈ B) (hb₁ : b₁ ∈ B) :
    disjointSumMap p μ (b₀, b₁) ∈ disjointSum p μ B :=
  (mem_disjointSum_iff p μ B).mpr ⟨b₀, hb₀, b₁, hb₁, rfl⟩

/-- If `B` is closed in `Lp ℝ p μ`, then `disjointSum p μ B` is closed in
`Lp ℝ p (μ.prod fairBoolMeasure)`. -/
theorem isClosed_disjointSum (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {B : Submodule ℝ (Lp ℝ p μ)}
    (hB : IsClosed (B : Set (Lp ℝ p μ))) :
    IsClosed (disjointSum p μ B : Set (Lp ℝ p (μ.prod fairBoolMeasure))) := by
  have heq : (disjointSum p μ B : Set (Lp ℝ p (μ.prod fairBoolMeasure))) =
      ((disjointSumSlice p μ false) ⁻¹' (B : Set (Lp ℝ p μ))) ∩
        ((disjointSumSlice p μ true) ⁻¹' (B : Set (Lp ℝ p μ))) := by
    ext f; exact mem_disjointSum_iff_slices p μ B
  rw [heq]
  exact (hB.preimage (disjointSumSlice p μ false).continuous).inter
    (hB.preimage (disjointSumSlice p μ true).continuous)

/-- If `B` contains the constant function `1`, then `disjointSum p μ B` also contains `1`. -/
theorem const_one_mem_disjointSum (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {B : Submodule ℝ (Lp ℝ p μ)}
    (h1 : (memLp_const (1 : ℝ)).toLp (fun _ : Ω ↦ (1 : ℝ)) ∈ B) :
    (memLp_const (1 : ℝ)).toLp (fun _ : Ω × Bool ↦ (1 : ℝ)) ∈ disjointSum p μ B := by
  rw [← disjointSumMap_const_one p μ]
  exact disjointSumMap_mem_disjointSum p μ h1 h1

private lemma map_disjointSumMap_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] (b₀ b₁ : Lp ℝ p μ) :
    (μ.prod fairBoolMeasure).map (disjointSumMap p μ (b₀, b₁) : Ω × Bool → ℝ) =
      (1 / 2 : ℝ≥0∞) • μ.map (b₀ : Ω → ℝ) + (1 / 2 : ℝ≥0∞) • μ.map (b₁ : Ω → ℝ) := by
  let b₀_mk : Ω → ℝ := (Lp.aestronglyMeasurable b₀).mk b₀
  let b₁_mk : Ω → ℝ := (Lp.aestronglyMeasurable b₁).mk b₁
  have hb₀_m : Measurable b₀_mk := (Lp.aestronglyMeasurable b₀).stronglyMeasurable_mk.measurable
  have hb₁_m : Measurable b₁_mk := (Lp.aestronglyMeasurable b₁).stronglyMeasurable_mk.measurable
  have hb₀_ae : (b₀ : Ω → ℝ) =ᵐ[μ] b₀_mk := (Lp.aestronglyMeasurable b₀).ae_eq_mk
  have hb₁_ae : (b₁ : Ω → ℝ) =ᵐ[μ] b₁_mk := (Lp.aestronglyMeasurable b₁).ae_eq_mk
  let h : Ω × Bool → ℝ := fun z ↦ if z.2 then b₁_mk z.1 else b₀_mk z.1
  have hm_h : Measurable h :=
    (hb₁_m.comp measurable_fst).ite (measurable_snd (measurableSet_singleton true))
      (hb₀_m.comp measurable_fst)
  have hae : (disjointSumMap p μ (b₀, b₁) : Ω × Bool → ℝ) =ᵐ[μ.prod fairBoolMeasure] h :=
    (coeFn_disjointSumMap p μ (b₀, b₁)).trans
      (ae_iff_prod_fairBoolMeasure.mpr ⟨hb₀_ae.mono fun ω hω ↦ by simpa [h] using hω,
        hb₁_ae.mono fun ω hω ↦ by simpa [h] using hω⟩)
  rw [Measure.map_congr hae, Measure.map_congr hb₀_ae, Measure.map_congr hb₁_ae]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hm_h hs, prod_fairBoolMeasure_eq]
  simp only [FunLike.coe_add, smul_apply, Pi.add_apply, smul_eq_mul,
    Measure.map_apply (measurableEmbedding_prodMk_const false).measurable (hm_h hs),
    Measure.map_apply (measurableEmbedding_prodMk_const true).measurable (hm_h hs),
    Measure.map_apply hb₀_m hs, Measure.map_apply hb₁_m hs]
  have hpre0 : (fun ω ↦ (ω, false)) ⁻¹' (h ⁻¹' s) = b₀_mk ⁻¹' s := by ext; simp [h]
  have hpre1 : (fun ω ↦ (ω, true)) ⁻¹' (h ⁻¹' s) = b₁_mk ⁻¹' s := by ext; simp [h]
  rw [hpre0, hpre1]

private def disjointSumSliceSub (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (B : Submodule ℝ (Lp ℝ p μ)) (b : Bool) :
    disjointSum p μ B →ₗ[ℝ] B where
  toFun f := ⟨disjointSumSlice p μ b f.1, by
    cases b
    · exact ((mem_disjointSum_iff_slices p μ B).mp f.2).1
    · exact ((mem_disjointSum_iff_slices p μ B).mp f.2).2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private def disjointSumIsoMap (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {B₁ : Submodule ℝ (Lp ℝ p μ₁)} {B₂ : Submodule ℝ (Lp ℝ p μ₂)}
    (e : DistributionalIso p B₁ B₂) : disjointSum p μ₁ B₁ →ₗ[ℝ] disjointSum p μ₂ B₂ where
  toFun f :=
    ⟨disjointSumMap p μ₂
      ((e (disjointSumSliceSub p μ₁ B₁ false f)).1,
        (e (disjointSumSliceSub p μ₁ B₁ true f)).1),
      disjointSumMap_mem_disjointSum p μ₂ (e _).2 (e _).2⟩
  map_add' f₁ f₂ := Subtype.ext (by
    change disjointSumMap p μ₂
      ((e (disjointSumSliceSub p μ₁ B₁ false (f₁ + f₂))).1,
        (e (disjointSumSliceSub p μ₁ B₁ true (f₁ + f₂))).1) =
      disjointSumMap p μ₂ _ + disjointSumMap p μ₂ _
    rw [map_add (disjointSumSliceSub p μ₁ B₁ false), map_add (disjointSumSliceSub p μ₁ B₁ true),
      map_add e, map_add e, Submodule.coe_add, Submodule.coe_add, ← Prod.mk_add_mk, map_add])
  map_smul' c f := Subtype.ext (by
    change disjointSumMap p μ₂
      ((e (disjointSumSliceSub p μ₁ B₁ false (c • f))).1,
        (e (disjointSumSliceSub p μ₁ B₁ true (c • f))).1) =
      c • disjointSumMap p μ₂ _
    rw [map_smul (disjointSumSliceSub p μ₁ B₁ false), map_smul (disjointSumSliceSub p μ₁ B₁ true),
      map_smul e, map_smul e, Submodule.coe_smul, Submodule.coe_smul, ← Prod.smul_mk, map_smul])

/-- Distributional isomorphisms induce distributional isomorphisms between disjoint sums. -/
def disjointSumDistributionalIso (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {B₁ : Submodule ℝ (Lp ℝ p μ₁)} {B₂ : Submodule ℝ (Lp ℝ p μ₂)}
    (e : DistributionalIso p B₁ B₂) :
    DistributionalIso p (disjointSum p μ₁ B₁) (disjointSum p μ₂ B₂) :=
  { toLinearEquiv :=
      { toLinearMap := disjointSumIsoMap p e
        invFun := disjointSumIsoMap p e.symm
        left_inv := fun f ↦ Subtype.ext (by
          change disjointSumMap p μ₁ _ = f.1
          simp only [disjointSumIsoMap, disjointSumSliceSub, LinearMap.coe_mk, AddHom.coe_mk,
            disjointSumSlice_disjointSumMap_false, disjointSumSlice_disjointSumMap_true]
          have h := (mem_disjointSum_iff_slices p μ₁ B₁).mp f.2
          have h0 : (e.symm (e ⟨disjointSumSlice p μ₁ false f.1, h.1⟩)).1 =
              disjointSumSlice p μ₁ false f.1 := congrArg Subtype.val (e.symm_apply_apply _)
          have h1 : (e.symm (e ⟨disjointSumSlice p μ₁ true f.1, h.2⟩)).1 =
              disjointSumSlice p μ₁ true f.1 := congrArg Subtype.val (e.symm_apply_apply _)
          rw [h0, h1, disjointSumMap_slices])
        right_inv := fun g ↦ Subtype.ext (by
          change disjointSumMap p μ₂ _ = g.1
          simp only [disjointSumIsoMap, disjointSumSliceSub, LinearMap.coe_mk, AddHom.coe_mk,
            disjointSumSlice_disjointSumMap_false, disjointSumSlice_disjointSumMap_true]
          have h := (mem_disjointSum_iff_slices p μ₂ B₂).mp g.2
          have h0 : (e (e.symm ⟨disjointSumSlice p μ₂ false g.1, h.1⟩)).1 =
              disjointSumSlice p μ₂ false g.1 := congrArg Subtype.val (e.apply_symm_apply _)
          have h1 : (e (e.symm ⟨disjointSumSlice p μ₂ true g.1, h.2⟩)).1 =
              disjointSumSlice p μ₂ true g.1 := congrArg Subtype.val (e.apply_symm_apply _)
          rw [h0, h1, disjointSumMap_slices]) }
    identDistrib' := fun f ↦ by
      let b₀ : B₁ := disjointSumSliceSub p μ₁ B₁ false f
      let b₁ : B₁ := disjointSumSliceSub p μ₁ B₁ true f
      have hf_eq : f.1 = disjointSumMap p μ₁ (b₀.1, b₁.1) := (disjointSumMap_slices p μ₁ f.1).symm
      have hg_eq : (disjointSumIsoMap p e f).1 = disjointSumMap p μ₂ ((e b₀).1, (e b₁).1) := rfl
      refine ⟨(Lp.aestronglyMeasurable f.1).aemeasurable,
        (Lp.aestronglyMeasurable _).aemeasurable, ?_⟩
      change (μ₁.prod fairBoolMeasure).map (f.1 : Ω₁ × Bool → ℝ) =
        (μ₂.prod fairBoolMeasure).map ((disjointSumIsoMap p e f).1 : Ω₂ × Bool → ℝ)
      rw [hf_eq, hg_eq, map_disjointSumMap_eq μ₁ p b₀.1 b₁.1,
        map_disjointSumMap_eq μ₂ p (e b₀).1 (e b₁).1,
        (e.identDistrib b₀).map_eq, (e.identDistrib b₁).map_eq] }

/-- If `B₁` and `B₂` are distributionally isomorphic, then so are `disjointSum p μ₁ B₁` and
`disjointSum p μ₂ B₂`. -/
theorem disjointSum_isDistributionallyIsomorphic (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {B₁ : Submodule ℝ (Lp ℝ p μ₁)} {B₂ : Submodule ℝ (Lp ℝ p μ₂)}
    (h : IsDistributionallyIsomorphic p B₁ B₂) :
    IsDistributionallyIsomorphic p (disjointSum p μ₁ B₁) (disjointSum p μ₂ B₂) :=
  ⟨disjointSumDistributionalIso p h.some⟩

end DisjointSum

/-! ### Part 2: Independent Sum `(∑_n B_n)_{Ind, p}` and Remark 4.4 -/

section IndepSum

/-- The canonical isometric coordinate lift `Lp ℝ p (μ n) →L[ℝ] Lp ℝ p (Measure.infinitePi μ)`
given by composition with `Function.eval n`. -/
@[expose]
def indepLiftCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (n : ℕ) :
    Lp ℝ p (μ n) →L[ℝ] Lp ℝ p (Measure.infinitePi μ) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (Function.eval n)
    (measurePreserving_eval_infinitePi μ n)).toContinuousLinearMap

/-- Definitional unfolding of `indepLiftCLM`. -/
theorem indepLiftCLM_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (n : ℕ) :
    indepLiftCLM p μ n =
      (Lp.compMeasurePreservingₗᵢ ℝ (Function.eval n)
        (measurePreserving_eval_infinitePi μ n)).toContinuousLinearMap := rfl

/-- Almost-everywhere evaluation formula for `indepLiftCLM`. -/
theorem coeFn_indepLiftCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (n : ℕ) (f : Lp ℝ p (μ n)) :
    (indepLiftCLM p μ n f : (∀ k, Ω k) → ℝ) =ᵐ[Measure.infinitePi μ]
      fun ω ↦ (f : Ω n → ℝ) (ω n) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_eval_infinitePi μ n)

@[simp]
theorem norm_indepLiftCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (n : ℕ) (f : Lp ℝ p (μ n)) :
    ‖indepLiftCLM p μ n f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (measurePreserving_eval_infinitePi μ n)

/-- `indepLiftCLM` preserves distributions of all elements of `Lp ℝ p (μ n)`. -/
theorem identDistrib_indepLiftCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (n : ℕ) (f : Lp ℝ p (μ n)) :
    IdentDistrib (f : Ω n → ℝ) (indepLiftCLM p μ n f : (∀ k, Ω k) → ℝ)
      (μ n) (Measure.infinitePi μ) := by
  have hmp := measurePreserving_eval_infinitePi μ n
  have h1 : IdentDistrib (f : Ω n → ℝ) (fun ω ↦ (f : Ω n → ℝ) (ω n))
      (μ n) (Measure.infinitePi μ) := by
    refine ⟨(Lp.aestronglyMeasurable f).aemeasurable,
      (Lp.aestronglyMeasurable f).aemeasurable.comp_quasiMeasurePreserving
        hmp.quasiMeasurePreserving, ?_⟩
    have ham_map : AEMeasurable (f : Ω n → ℝ) ((Measure.infinitePi μ).map (Function.eval n)) := by
      rw [hmp.map_eq]; exact (Lp.aestronglyMeasurable f).aemeasurable
    calc (μ n).map (f : Ω n → ℝ)
        = ((Measure.infinitePi μ).map (Function.eval n)).map (f : Ω n → ℝ) := by rw [hmp.map_eq]
      _ = (Measure.infinitePi μ).map (fun ω ↦ (f : Ω n → ℝ) (ω n)) :=
          AEMeasurable.map_map_of_aemeasurable ham_map hmp.measurable.aemeasurable
  exact h1.trans (IdentDistrib.of_ae_eq
    ((Lp.aestronglyMeasurable f).aemeasurable.comp_quasiMeasurePreserving
      hmp.quasiMeasurePreserving)
    (coeFn_indepLiftCLM p μ n f).symm)

/-- `indepLiftCLM` restricts to a distributional map on any submodule `B ≤ Lp ℝ p (μ n)`. -/
theorem isDistributionalMap_indepLiftCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (n : ℕ) (B : Submodule ℝ (Lp ℝ p (μ n))) :
    IsDistributionalMap (fun f : B ↦ indepLiftCLM p μ n f.1) :=
  fun f ↦ identDistrib_indepLiftCLM p μ n f.1

/-- `indepLiftCLM` sends the constant function `1` to the constant function `1`. -/
theorem indepLiftCLM_const_one (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (n : ℕ) :
    indepLiftCLM p μ n ((memLp_const (1 : ℝ)).toLp (fun _ : Ω n ↦ (1 : ℝ))) =
      (memLp_const (1 : ℝ)).toLp (fun _ : ∀ k, Ω k ↦ (1 : ℝ)) := by
  refine Lp.ext ?_
  have hmp := measurePreserving_eval_infinitePi μ n
  have h2 : (fun ω : ∀ k, Ω k ↦
      ((memLp_const (1 : ℝ)).toLp (fun _ : Ω n ↦ (1 : ℝ)) : Ω n → ℝ) (ω n)) =ᵐ[
      Measure.infinitePi μ] fun _ ↦ (1 : ℝ) :=
    hmp.quasiMeasurePreserving.ae_eq_comp
      (memLp_const (1 : ℝ) (μ := μ n) (p := p)).coeFn_toLp
  filter_upwards [coeFn_indepLiftCLM p μ n _, h2,
    (memLp_const (1 : ℝ) (μ := Measure.infinitePi μ) (p := p)).coeFn_toLp] with ω ha hb hc
  rw [ha, hb, hc]

/-- The independent sum `(∑_n B_n)_{Ind, p}` of a sequence of subspaces `B n ≤ Lp ℝ p (μ n)`,
defined as the closed linear span of the coordinate lifts in `Lp ℝ p (Measure.infinitePi μ)`. -/
@[expose]
def indepSum (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (B : ∀ n, Submodule ℝ (Lp ℝ p (μ n))) : Submodule ℝ (Lp ℝ p (Measure.infinitePi μ)) :=
  Submodule.topologicalClosure (⨆ n, (B n).map (indepLiftCLM p μ n).toLinearMap)

/-- Definitional unfolding of `indepSum`. -/
theorem indepSum_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (B : ∀ n, Submodule ℝ (Lp ℝ p (μ n))) :
    indepSum p μ B =
      Submodule.topologicalClosure (⨆ n, (B n).map (indepLiftCLM p μ n).toLinearMap) := rfl

/-- `indepSum p μ B` is always a closed subspace of `Lp ℝ p (Measure.infinitePi μ)`. -/
theorem isClosed_indepSum (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (B : ∀ n, Submodule ℝ (Lp ℝ p (μ n))) :
    IsClosed (indepSum p μ B : Set (Lp ℝ p (Measure.infinitePi μ))) :=
  Submodule.isClosed_topologicalClosure _

/-- Every coordinate lift of an element of `B n` belongs to `indepSum p μ B`. -/
theorem indepLiftCLM_mem_indepSum (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (B : ∀ n, Submodule ℝ (Lp ℝ p (μ n))) {n : ℕ} {f : Lp ℝ p (μ n)} (hf : f ∈ B n) :
    indepLiftCLM p μ n f ∈ indepSum p μ B :=
  Submodule.le_topologicalClosure _
    (Submodule.mem_iSup_of_mem n ⟨f, hf, rfl⟩)

/-- Reformulation of `indepSum` as the closed linear span of the union of lifted subspaces. -/
theorem indepSum_eq_closure_span_iUnion (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (B : ∀ n, Submodule ℝ (Lp ℝ p (μ n))) :
    indepSum p μ B = (Submodule.span ℝ (⋃ n,
      ((B n).map (indepLiftCLM p μ n).toLinearMap :
        Set (Lp ℝ p (Measure.infinitePi μ))))).topologicalClosure := by
  rw [indepSum_def, Submodule.iSup_eq_span]

/-- If some `B n` contains the constant function `1`, then `indepSum p μ B` contains `1`. -/
theorem const_one_mem_indepSum (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (B : ∀ n, Submodule ℝ (Lp ℝ p (μ n)))
    (h1 : ∃ n, (memLp_const (1 : ℝ)).toLp (fun _ : Ω n ↦ (1 : ℝ)) ∈ B n) :
    (memLp_const (1 : ℝ)).toLp (fun _ : ∀ k, Ω k ↦ (1 : ℝ)) ∈ indepSum p μ B := by
  obtain ⟨n, hn⟩ := h1
  rw [← indepLiftCLM_const_one p μ n]
  exact indepLiftCLM_mem_indepSum p μ B hn

private lemma sum_union_ite_left {E : Type*} [AddCommMonoid E] [DecidableEq ℕ]
    (s₁ s₂ : Finset ℕ) (f : ℕ → E) :
    (∑ n ∈ s₁ ∪ s₂, if n ∈ s₁ then f n else 0) = ∑ n ∈ s₁, f n := by
  rw [← Finset.sum_subset Finset.subset_union_left (fun n _ hn ↦ by simp [hn])]
  exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]

private lemma sum_union_ite_right {E : Type*} [AddCommMonoid E] [DecidableEq ℕ]
    (s₁ s₂ : Finset ℕ) (f : ℕ → E) :
    (∑ n ∈ s₁ ∪ s₂, if n ∈ s₂ then f n else 0) = ∑ n ∈ s₂, f n := by
  rw [Finset.union_comm]; exact sum_union_ite_left s₂ s₁ f

private lemma mem_iSup_lift_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (B : ∀ n, Submodule ℝ (Lp ℝ p (μ n))) {z : Lp ℝ p (Measure.infinitePi μ)} :
    z ∈ (⨆ n, (B n).map (indepLiftCLM p μ n).toLinearMap) ↔
      ∃ (s : Finset ℕ) (b : ∀ n, B n), z = ∑ n ∈ s, indepLiftCLM p μ n (b n).1 := by
  classical
  let M : Submodule ℝ (Lp ℝ p (Measure.infinitePi μ)) :=
    { carrier := {w | ∃ (s : Finset ℕ) (b : ∀ n, B n), w = ∑ n ∈ s, indepLiftCLM p μ n (b n).1}
      zero_mem' := ⟨∅, fun _ ↦ 0, by simp⟩
      add_mem' := by
        rintro x y ⟨s₁, b₁, rfl⟩ ⟨s₂, b₂, rfl⟩
        refine ⟨s₁ ∪ s₂, fun n ↦ (if n ∈ s₁ then b₁ n else 0) + (if n ∈ s₂ then b₂ n else 0), ?_⟩
        have hsum : ∀ (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (b : ∀ n, B n),
            (∑ n ∈ s, indepLiftCLM p μ n (if P n then b n else 0).1) =
              ∑ n ∈ s, if P n then indepLiftCLM p μ n (b n).1 else 0 := fun s P _ b ↦
          Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp
        simp only [Submodule.coe_add, map_add, Finset.sum_add_distrib, hsum,
          sum_union_ite_left, sum_union_ite_right]
      smul_mem' := by
        rintro c x ⟨s, b, rfl⟩
        refine ⟨s, fun n ↦ c • b n, ?_⟩
        simp [Finset.smul_sum, map_smul] }
  have hle : (⨆ n, (B n).map (indepLiftCLM p μ n).toLinearMap) ≤ M := by
    refine iSup_le fun n ↦ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨{n}, fun k ↦ if h : k = n then h ▸ ⟨x, hx⟩ else 0, by simp⟩
  refine ⟨fun hz ↦ hle hz, ?_⟩
  rintro ⟨s, b, rfl⟩
  exact Submodule.sum_mem _ fun n _ ↦ Submodule.mem_iSup_of_mem n ⟨(b n).1, (b n).2, rfl⟩

private lemma identDistrib_finset_sum_of_iIndep (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] {B : ∀ n, Submodule ℝ (Lp ℝ p (μ n))}
    {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {μ' : Measure Ω'}
    {S : ℕ → MeasurableSpace Ω'} (hSle : ∀ n, S n ≤ mΩ') (hS : ProbabilityTheory.iIndep S μ')
    {X : ℕ → Submodule ℝ (Lp ℝ p μ')} (e : ∀ n, DistributionalIso p (B n) (X n))
    (hX : ∀ n, X n ≤ lpMeas ℝ ℝ (S n) p μ') (s : Finset ℕ) (b : ∀ n, B n) :
    IdentDistrib
      ((∑ n ∈ s, indepLiftCLM p μ n (b n).1 : Lp ℝ p (Measure.infinitePi μ)) :
        (∀ k, Ω k) → ℝ)
      ((∑ n ∈ s, (e n (b n)).1 : Lp ℝ p μ') : Ω' → ℝ)
      (Measure.infinitePi μ) μ' := by
  let f_mk : ∀ n, Ω n → ℝ := fun n ↦ (Lp.aestronglyMeasurable (b n).1).mk (b n).1
  have hf_meas : ∀ n, Measurable (f_mk n) := fun n ↦
    (Lp.aestronglyMeasurable (b n).1).stronglyMeasurable_mk.measurable
  have hf_ae : ∀ n, ((b n).1 : Ω n → ℝ) =ᵐ[μ n] f_mk n := fun n ↦
    (Lp.aestronglyMeasurable (b n).1).ae_eq_mk
  have hg_asm : ∀ n, AEStronglyMeasurable[S n] ((e n (b n)).1 : Ω' → ℝ) μ' := fun n ↦
    mem_lpMeas_iff_aestronglyMeasurable.mp (hX n (e n (b n)).2)
  let g_mk : ∀ n, Ω' → ℝ := fun n ↦ (hg_asm n).mk ((e n (b n)).1 : Ω' → ℝ)
  have hg_measS : ∀ n, Measurable[S n] (g_mk n) := fun n ↦
    (hg_asm n).stronglyMeasurable_mk.measurable
  have hg_meas : ∀ n, Measurable (g_mk n) := fun n ↦ (hg_measS n).mono (hSle n) le_rfl
  have hg_ae : ∀ n, ((e n (b n)).1 : Ω' → ℝ) =ᵐ[μ'] g_mk n := fun n ↦ (hg_asm n).ae_eq_mk
  have hindep_g : iIndepFun g_mk μ' := by
    rw [iIndepFun_iff_iIndep]
    exact iIndep_of_iIndep_of_le hS fun n ↦ (hg_measS n).comap_le
  have hmap_g : μ'.map (fun ω' (n : s) ↦ g_mk n.1 ω') =
      Measure.pi (fun n : s ↦ μ'.map (g_mk n.1)) :=
    (hindep_g.restrict s).map_fun_eq_pi_map fun n ↦ (hg_meas n.1).aemeasurable
  have hmap_f : (Measure.infinitePi μ).map (fun ω (n : s) ↦ f_mk n.1 (ω n.1)) =
      Measure.pi (fun n : s ↦ (μ n.1).map (f_mk n.1)) := by
    have hcomp : (fun ω (n : s) ↦ f_mk n.1 (ω n.1)) =
        (fun (v : ∀ n : s, Ω n.1) (n : s) ↦ f_mk n.1 (v n)) ∘ s.restrict := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) s.measurable_restrict,
      Measure.infinitePi_map_restrict, Measure.pi_map_pi fun n ↦ (hf_meas n.1).aemeasurable]
  have hcoord : ∀ n : s, (μ n.1).map (f_mk n.1) = μ'.map (g_mk n.1) := fun n ↦ by
    have h1 := ((e n.1).identDistrib (b n.1)).map_eq
    have h2 : (μ n.1).map (f_mk n.1) = (μ n.1).map ((b n.1).1 : Ω n.1 → ℝ) :=
      Measure.map_congr (hf_ae n.1).symm
    have h3 : μ'.map (g_mk n.1) = μ'.map ((e n.1 (b n.1)).1 : Ω' → ℝ) :=
      Measure.map_congr (hg_ae n.1).symm
    exact h2.trans (h1.trans h3.symm)
  have htuple_mk : IdentDistrib
      (fun ω (n : s) ↦ f_mk n.1 (ω n.1)) (fun ω' (n : s) ↦ g_mk n.1 ω')
      (Measure.infinitePi μ) μ' := by
    refine ⟨(by fun_prop : Measurable _).aemeasurable,
      (by fun_prop : Measurable _).aemeasurable, ?_⟩
    rw [hmap_f, hmap_g]; congr 1; funext n; exact hcoord n
  have htuple_ae_f : (fun ω (n : s) ↦
      (indepLiftCLM p μ n.1 (b n.1).1 : (∀ k, Ω k) → ℝ) ω) =ᵐ[Measure.infinitePi μ]
      fun ω (n : s) ↦ f_mk n.1 (ω n.1) := by
    have hae : ∀ n : s, (indepLiftCLM p μ n.1 (b n.1).1 : (∀ k, Ω k) → ℝ) =ᵐ[Measure.infinitePi μ]
        fun ω ↦ f_mk n.1 (ω n.1) := fun n ↦
      (coeFn_indepLiftCLM p μ n.1 (b n.1).1).trans
        ((measurePreserving_eval_infinitePi μ n.1).quasiMeasurePreserving.ae_eq_comp
          (hf_ae n.1))
    exact (ae_all_iff.mpr hae).mono fun ω hω ↦ funext hω
  have htuple_ae_g : (fun ω' (n : s) ↦ ((e n.1 (b n.1)).1 : Ω' → ℝ) ω') =ᵐ[μ']
      fun ω' (n : s) ↦ g_mk n.1 ω' :=
    (ae_all_iff.mpr fun n : s ↦ hg_ae n.1).mono fun ω' hω' ↦ funext hω'
  have htuple_am_f : AEMeasurable
      (fun ω (n : s) ↦ (indepLiftCLM p μ n.1 (b n.1).1 : (∀ k, Ω k) → ℝ) ω)
      (Measure.infinitePi μ) :=
    aemeasurable_pi_iff.mpr fun n ↦ (Lp.aestronglyMeasurable _).aemeasurable
  have htuple_am_g : AEMeasurable
      (fun ω' (n : s) ↦ ((e n.1 (b n.1)).1 : Ω' → ℝ) ω') μ' :=
    aemeasurable_pi_iff.mpr fun n ↦ (Lp.aestronglyMeasurable _).aemeasurable
  have htuple : IdentDistrib
      (fun ω (n : s) ↦ (indepLiftCLM p μ n.1 (b n.1).1 : (∀ k, Ω k) → ℝ) ω)
      (fun ω' (n : s) ↦ ((e n.1 (b n.1)).1 : Ω' → ℝ) ω')
      (Measure.infinitePi μ) μ' :=
    ((IdentDistrib.of_ae_eq htuple_am_f htuple_ae_f).trans htuple_mk).trans
      (IdentDistrib.of_ae_eq htuple_am_g htuple_ae_g).symm
  have hsum_id := htuple.comp (u := fun v : s → ℝ ↦ ∑ n : s, v n) (by fun_prop)
  have hsum_f : ((∑ n ∈ s, indepLiftCLM p μ n (b n).1 : Lp ℝ p (Measure.infinitePi μ)) :
      (∀ k, Ω k) → ℝ) =ᵐ[Measure.infinitePi μ]
      (fun v : s → ℝ ↦ ∑ n : s, v n) ∘
        (fun ω (n : s) ↦ (indepLiftCLM p μ n.1 (b n.1).1 : (∀ k, Ω k) → ℝ) ω) := by
    filter_upwards [Lp.coeFn_finsetSum s (fun n ↦ indepLiftCLM p μ n (b n).1)] with ω hω
    rw [hω, Finset.sum_apply, Function.comp_apply]
    exact (Finset.sum_coe_sort s
      fun n ↦ ((indepLiftCLM p μ n (b n).1 : (∀ k, Ω k) → ℝ) ω)).symm
  have hsum_g : ((∑ n ∈ s, (e n (b n)).1 : Lp ℝ p μ') : Ω' → ℝ) =ᵐ[μ']
      (fun v : s → ℝ ↦ ∑ n : s, v n) ∘
        (fun ω' (n : s) ↦ ((e n.1 (b n.1)).1 : Ω' → ℝ) ω') := by
    filter_upwards [Lp.coeFn_finsetSum s (fun n ↦ (e n (b n)).1)] with ω' hω'
    rw [hω', Finset.sum_apply, Function.comp_apply]
    exact (Finset.sum_coe_sort s fun n ↦ ((e n (b n)).1 : Ω' → ℝ) ω').symm
  exact ((IdentDistrib.of_ae_eq (Lp.aestronglyMeasurable _).aemeasurable hsum_f).trans
    hsum_id).trans (IdentDistrib.of_ae_eq (Lp.aestronglyMeasurable _).aemeasurable hsum_g).symm

private lemma denseRange_inclusion_topologicalClosure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : Submodule ℝ E) :
    DenseRange (Submodule.inclusion (Submodule.le_topologicalClosure A)) := by
  rintro ⟨z, hz⟩
  change z ∈ closure (A : Set E) at hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.mp hz ε hε
  exact ⟨⟨w, Submodule.le_topologicalClosure A hw⟩, ⟨⟨w, hw⟩, rfl⟩, hzw⟩

/-- Canonical distributional isomorphism between `indepSum p μ B` and `closure (⨆ n, X n)` for
independent distributional copies `X n` (`S n`-measurable with `iIndep S μ'`), mapping each
coordinate lift `indepLiftCLM p μ n b` to `e n b` (Remark 4.4 / `\label{rem for ind sum}`). -/
def indepSumDistributionalIso (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (B : ∀ n, Submodule ℝ (Lp ℝ p (μ n))) {Ω' : Type*} [mΩ' : MeasurableSpace Ω']
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {S : ℕ → MeasurableSpace Ω'}
    (hSle : ∀ n, S n ≤ mΩ') (hS : ProbabilityTheory.iIndep S μ')
    {X : ℕ → Submodule ℝ (Lp ℝ p μ')} (e : ∀ n, DistributionalIso p (B n) (X n))
    (hX : ∀ n, X n ≤ lpMeas ℝ ℝ (S n) p μ') :
    DistributionalIso p (indepSum p μ B) (Submodule.topologicalClosure (⨆ n, X n)) := by
  classical
  let B_alg : Submodule ℝ (Lp ℝ p (Measure.infinitePi μ)) :=
    ⨆ n, (B n).map (indepLiftCLM p μ n).toLinearMap
  let X_alg : Submodule ℝ (Lp ℝ p μ') := ⨆ n, X n
  let B_cl := indepSum p μ B
  let X_cl := Submodule.topologicalClosure X_alg
  let _ : CompleteSpace B_cl := (Submodule.isClosed_topologicalClosure B_alg).completeSpace_coe
  let _ : CompleteSpace X_cl := (Submodule.isClosed_topologicalClosure X_alg).completeSpace_coe
  have hite_L : ∀ (t : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (b : ∀ n, B n),
      (∑ n ∈ t, indepLiftCLM p μ n (if P n then b n else 0).1) =
        ∑ n ∈ t, if P n then indepLiftCLM p μ n (b n).1 else 0 := fun t P _ b ↦
    Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp
  have hite_R : ∀ (t : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (b : ∀ n, B n),
      (∑ n ∈ t, (e n (if P n then b n else 0)).1) =
        ∑ n ∈ t, if P n then (e n (b n)).1 else 0 := fun t P _ b ↦
    Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> simp
  have hwd_B : ∀ (s₁ s₂ : Finset ℕ) (b₁ b₂ : ∀ n, B n),
      (∑ n ∈ s₁, indepLiftCLM p μ n (b₁ n).1) = (∑ n ∈ s₂, indepLiftCLM p μ n (b₂ n).1) →
      (∑ n ∈ s₁, (e n (b₁ n)).1) = (∑ n ∈ s₂, (e n (b₂ n)).1) := by
    intro s₁ s₂ b₁ b₂ hsum
    let d : ∀ n, B n := fun n ↦ (if n ∈ s₁ then b₁ n else 0) - (if n ∈ s₂ then b₂ n else 0)
    have hL : (∑ n ∈ s₁ ∪ s₂, indepLiftCLM p μ n (d n).1) = 0 := by
      simp only [d, Submodule.coe_sub, map_sub, Finset.sum_sub_distrib, hite_L]
      rw [sum_union_ite_left, sum_union_ite_right, hsum, sub_self]
    have hid := identDistrib_finset_sum_of_iIndep p μ hSle hS e hX (s₁ ∪ s₂) d
    have hnorm : ‖∑ n ∈ s₁ ∪ s₂, (e n (d n)).1‖ = 0 := by
      rw [Lp.norm_def, ← hid.eLpNorm_eq p, ← Lp.norm_def, hL, norm_zero]
    have hR := norm_eq_zero.mp hnorm
    simp only [d, map_sub, Submodule.coe_sub, Finset.sum_sub_distrib, hite_R] at hR
    rwa [sum_union_ite_left, sum_union_ite_right, sub_eq_zero] at hR
  have hex_B : ∀ z : B_alg, ∃ (s : Finset ℕ) (b : ∀ n, B n),
      z.1 = ∑ n ∈ s, indepLiftCLM p μ n (b n).1 := fun z ↦ (mem_iSup_lift_iff p μ B).mp z.2
  let rawFun : B_alg → Lp ℝ p μ' := fun z ↦
    ∑ n ∈ (hex_B z).choose, (e n ((hex_B z).choose_spec.choose n)).1
  have hrawFun_eq : ∀ (z : B_alg) (s : Finset ℕ) (b : ∀ n, B n),
      z.1 = ∑ n ∈ s, indepLiftCLM p μ n (b n).1 → rawFun z = ∑ n ∈ s, (e n (b n)).1 :=
    fun z s b hzb ↦ hwd_B _ s _ b ((hex_B z).choose_spec.choose_spec.symm.trans hzb)
  have hrawFun_mem : ∀ z : B_alg, rawFun z ∈ X_cl := fun z ↦
    Submodule.le_topologicalClosure _
      (Submodule.sum_mem _ fun n _ ↦ Submodule.mem_iSup_of_mem n (e n _).2)
  let rawLin : B_alg →ₗ[ℝ] X_cl :=
    { toFun := fun z ↦ ⟨rawFun z, hrawFun_mem z⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext (by
        obtain ⟨s₁, b₁, hz₁⟩ := hex_B z₁
        obtain ⟨s₂, b₂, hz₂⟩ := hex_B z₂
        let b : ∀ n, B n := fun n ↦ (if n ∈ s₁ then b₁ n else 0) + (if n ∈ s₂ then b₂ n else 0)
        have hsum : (z₁ + z₂).1 = ∑ n ∈ s₁ ∪ s₂, indepLiftCLM p μ n (b n).1 := by
          change z₁.1 + z₂.1 = _; rw [hz₁, hz₂]
          simp only [b, Submodule.coe_add, map_add, Finset.sum_add_distrib, hite_L]
          rw [sum_union_ite_left, sum_union_ite_right]
        change rawFun (z₁ + z₂) = rawFun z₁ + rawFun z₂
        rw [hrawFun_eq (z₁ + z₂) (s₁ ∪ s₂) b hsum, hrawFun_eq z₁ s₁ b₁ hz₁,
          hrawFun_eq z₂ s₂ b₂ hz₂]
        simp only [b, map_add, Submodule.coe_add, Finset.sum_add_distrib, hite_R]
        rw [sum_union_ite_left, sum_union_ite_right])
      map_smul' := fun c z ↦ Subtype.ext (by
        obtain ⟨s, b, hz⟩ := hex_B z
        have hsum : (c • z).1 = ∑ n ∈ s, indepLiftCLM p μ n (c • b n).1 := by
          change c • z.1 = _; rw [hz, Finset.smul_sum]; simp [map_smul]
        change rawFun (c • z) = c • rawFun z
        rw [hrawFun_eq (c • z) s (fun n ↦ c • b n) hsum, hrawFun_eq z s b hz]
        simp [Finset.smul_sum, map_smul]) }
  have hraw_id : ∀ z : B_alg,
      IdentDistrib (z.1 : (∀ k, Ω k) → ℝ) ((rawLin z).1 : Ω' → ℝ)
        (Measure.infinitePi μ) μ' := fun z ↦ by
    obtain ⟨s, b, hzb⟩ := hex_B z
    change IdentDistrib (z.1 : (∀ k, Ω k) → ℝ) (rawFun z : Ω' → ℝ) (Measure.infinitePi μ) μ'
    rw [hzb, hrawFun_eq z s b hzb]
    exact identDistrib_finset_sum_of_iIndep p μ hSle hS e hX s b
  have hraw_norm : ∀ z : B_alg, ‖rawLin z‖ = ‖z‖ := fun z ↦ by
    change ‖(rawLin z).1‖ = ‖z.1‖
    rw [Lp.norm_def, Lp.norm_def, (hraw_id z).eLpNorm_eq p]
  let inclB : B_alg →ₗ[ℝ] B_cl := Submodule.inclusion (Submodule.le_topologicalClosure B_alg)
  let inclX : X_alg →ₗ[ℝ] X_cl := Submodule.inclusion (Submodule.le_topologicalClosure X_alg)
  have hB_dense : DenseRange inclB := denseRange_inclusion_topologicalClosure B_alg
  have hX_dense : DenseRange inclX := denseRange_inclusion_topologicalClosure X_alg
  let T_li : B_cl →ₗᵢ[ℝ] X_cl :=
    rawLin.extendOfIsometry hB_dense fun w ↦ by rw [hraw_norm w]; rfl
  have hT_eq : ∀ z : B_alg, T_li (inclB z) = rawLin z := rawLin.extendOfIsometry_eq hB_dense _
  have hT_closed : IsClosed (Set.range T_li) :=
    T_li.isometry.antilipschitzWith.isClosed_range T_li.isometry.uniformContinuous
  have hX_in_range : ∀ y : X_alg, inclX y ∈ Set.range T_li := fun ⟨y, hy⟩ ↦ by
    have hsub : X_alg ≤ (T_li.toLinearMap.range).map X_cl.subtype := by
      refine iSup_le fun n x hx ↦ ?_
      let b : B n := (e n).symm ⟨x, hx⟩
      let z : B_alg := ⟨indepLiftCLM p μ n b.1, Submodule.mem_iSup_of_mem n ⟨b.1, b.2, rfl⟩⟩
      refine ⟨T_li (inclB z), ⟨inclB z, rfl⟩, ?_⟩
      change (T_li (inclB z)).1 = x
      rw [hT_eq z]
      have hz_sum : z.1 = ∑ k ∈ {n}, indepLiftCLM p μ k (if h : k = n then h ▸ b else 0).1 := by
        simp [z]
      change rawFun z = x
      rw [hrawFun_eq z {n} _ hz_sum]
      simp [b]
    rcases hsub hy with ⟨w, ⟨z, rfl⟩, hw⟩
    exact ⟨z, Subtype.ext hw⟩
  have hT_surj : Function.Surjective T_li := fun y ↦ by
    have hy_cl : y ∈ closure (Set.range T_li) :=
      closure_mono (Set.range_subset_iff.mpr hX_in_range) (hX_dense y)
    rwa [hT_closed.closure_eq] at hy_cl
  let E : B_cl ≃ₗᵢ[ℝ] X_cl := LinearIsometryEquiv.ofSurjective T_li hT_surj
  refine { toLinearEquiv := E.toLinearEquiv, identDistrib' := fun z ↦ ?_ }
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp
    (show (z : Lp ℝ p (Measure.infinitePi μ)) ∈ closure (B_alg : Set _) by
      rw [← Submodule.topologicalClosure_coe]; exact z.2)
  have hlimB : Tendsto (fun k ↦ (inclB ⟨u k, hu_mem k⟩).1) atTop (𝓝 z.1) := hu_lim
  have hlimX : Tendsto (fun k ↦ (T_li (inclB ⟨u k, hu_mem k⟩)).1) atTop (𝓝 (E z).1) := by
    have hET : E z = T_li z := rfl
    rw [hET]
    exact (continuous_subtype_val.tendsto (T_li z)).comp
      ((T_li.continuous.tendsto z).comp (tendsto_subtype_rng.mpr hlimB))
  refine identDistrib_of_tendsto_Lp hlimB hlimX fun k ↦ ?_
  rw [hT_eq ⟨u k, hu_mem k⟩]
  exact hraw_id ⟨u k, hu_mem k⟩

/-- **Remark 4.4**: if `X n` are independent distributional copies of
`B n` measurable with respect to independent sub-σ-algebras `S n`, then `indepSum p μ B` is
distributionally isomorphic to the closed linear span `(⨆ n, X n).topologicalClosure`. -/
theorem indepSum_isDistributionallyIsomorphic (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (B : ∀ n, Submodule ℝ (Lp ℝ p (μ n))) {Ω' : Type*} [mΩ' : MeasurableSpace Ω']
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {S : ℕ → MeasurableSpace Ω'}
    (hSle : ∀ n, S n ≤ mΩ') (hS : ProbabilityTheory.iIndep S μ')
    {X : ℕ → Submodule ℝ (Lp ℝ p μ')} (e : ∀ n, DistributionalIso p (B n) (X n))
    (hX : ∀ n, X n ≤ lpMeas ℝ ℝ (S n) p μ') :
    IsDistributionallyIsomorphic p (indepSum p μ B) (Submodule.topologicalClosure (⨆ n, X n)) :=
  ⟨indepSumDistributionalIso p μ B hSle hS e hX⟩

/-- Reindexing an independent sum along any bijection `σ : ℕ ≃ ℕ` yields a distributional
isomorphism. -/
def indepSum_reIndex_distributionalIso (p : ℝ≥0∞) [Fact (1 ≤ p)] {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (B : ∀ n, Submodule ℝ (Lp ℝ p (μ n))) (σ : ℕ ≃ ℕ) :
    DistributionalIso p (indepSum p (fun n ↦ μ (σ n)) (fun n ↦ B (σ n)))
      (indepSum p μ B) := by
  let φ : (∀ n, Ω (σ n)) ≃ᵐ (∀ n, Ω n) := MeasurableEquiv.piCongrLeft Ω σ
  have hmp : MeasurePreserving φ (Measure.infinitePi (fun n ↦ μ (σ n)))
      (Measure.infinitePi μ) := ⟨φ.measurable, Measure.infinitePi_map_piCongrLeft μ σ⟩
  have hmp_inv : MeasurePreserving φ.symm (Measure.infinitePi μ)
      (Measure.infinitePi (fun n ↦ μ (σ n))) := hmp.symm φ
  let E : Lp ℝ p (Measure.infinitePi (fun n ↦ μ (σ n))) ≃ₗᵢ[ℝ]
      Lp ℝ p (Measure.infinitePi μ) :=
    { toLinearMap := (Lp.compMeasurePreservingₗᵢ ℝ φ.symm hmp_inv).toLinearMap
      invFun := Lp.compMeasurePreservingₗᵢ ℝ φ hmp
      left_inv := fun f ↦ Lp.ext (by
        have hae := Lp.coeFn_compMeasurePreserving
          (Lp.compMeasurePreservingₗᵢ ℝ φ.symm hmp_inv f) hmp
        have hcomp := hmp.quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving f hmp_inv)
        filter_upwards [hae, hcomp] with ω h1 h2
        exact h1.trans (h2.trans (congrArg (f : _ → ℝ) (φ.symm_apply_apply ω))))
      right_inv := fun g ↦ Lp.ext (by
        have hae := Lp.coeFn_compMeasurePreserving
          (Lp.compMeasurePreservingₗᵢ ℝ φ hmp g) hmp_inv
        have hcomp := hmp_inv.quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving g hmp)
        filter_upwards [hae, hcomp] with ω h1 h2
        exact h1.trans (h2.trans (congrArg (g : _ → ℝ) (φ.apply_symm_apply ω))))
      norm_map' := fun f ↦ Lp.norm_compMeasurePreserving f hmp_inv }
  have hE_lift : ∀ (n : ℕ) (b : Lp ℝ p (μ (σ n))),
      E (indepLiftCLM p (fun k ↦ μ (σ k)) n b) = indepLiftCLM p μ (σ n) b := fun n b ↦ by
    refine Lp.ext ?_
    have h1 := Lp.coeFn_compMeasurePreserving (indepLiftCLM p (fun k ↦ μ (σ k)) n b) hmp_inv
    have h2 := hmp_inv.quasiMeasurePreserving.ae_eq_comp
      (coeFn_indepLiftCLM p (fun k ↦ μ (σ k)) n b)
    have h3 := coeFn_indepLiftCLM p μ (σ n) b
    filter_upwards [h1, h2, h3] with ω ha hb hc
    have hpt : (φ.symm ω) n = ω (σ n) := Equiv.piCongrLeft_symm_apply Ω σ ω n
    exact ((ha.trans hb).trans (congrArg (b : Ω (σ n) → ℝ) hpt)).trans hc.symm
  have hEsymm_lift : ∀ (n : ℕ) (b : Lp ℝ p (μ (σ n))),
      E.symm (indepLiftCLM p μ (σ n) b) = indepLiftCLM p (fun k ↦ μ (σ k)) n b := fun n b ↦ by
    rw [← hE_lift n b]; exact E.symm_apply_apply _
  let B₁ := indepSum p (fun n ↦ μ (σ n)) (fun n ↦ B (σ n))
  let B₂ := indepSum p μ B
  have hfwd : ∀ f : B₁, E f.1 ∈ B₂ := fun ⟨f, hf⟩ ↦ by
    have hsub : B₁ ≤ B₂.comap E.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_
        ((isClosed_indepSum p μ B).preimage E.continuous)
      refine iSup_le fun n ↦ ?_
      rintro _ ⟨b, hb, rfl⟩
      change E (indepLiftCLM p (fun k ↦ μ (σ k)) n b) ∈ B₂
      rw [hE_lift n b]
      exact indepLiftCLM_mem_indepSum p μ B hb
    exact hsub hf
  have hinv : ∀ g : B₂, E.symm g.1 ∈ B₁ := fun ⟨g, hg⟩ ↦ by
    have hsub : B₂ ≤ B₁.comap E.symm.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_
        ((isClosed_indepSum p (fun n ↦ μ (σ n)) (fun n ↦ B (σ n))).preimage E.symm.continuous)
      rw [← σ.iSup_comp]
      refine iSup_le fun n ↦ ?_
      rintro _ ⟨b, hb, rfl⟩
      change E.symm (indepLiftCLM p μ (σ n) b) ∈ B₁
      rw [hEsymm_lift n b]
      exact indepLiftCLM_mem_indepSum p (fun k ↦ μ (σ k)) (fun k ↦ B (σ k)) hb
    exact hsub hg
  refine
    { toLinearEquiv :=
        { toFun := fun f ↦ ⟨E f.1, hfwd f⟩, invFun := fun g ↦ ⟨E.symm g.1, hinv g⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add E _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul E _ _)
          left_inv := fun f ↦ Subtype.ext (E.symm_apply_apply f.1)
          right_inv := fun g ↦ Subtype.ext (E.apply_symm_apply g.1) }
      identDistrib' := fun f ↦ by
        refine ⟨(Lp.aestronglyMeasurable f.1).aemeasurable,
          (Lp.aestronglyMeasurable (E f.1)).aemeasurable, ?_⟩
        change (Measure.infinitePi (fun n ↦ μ (σ n))).map (f.1 : (∀ n, Ω (σ n)) → ℝ) =
          (Measure.infinitePi μ).map (E f.1 : (∀ n, Ω n) → ℝ)
        have hcomp : (E f.1 : (∀ n, Ω n) → ℝ) =ᵐ[Measure.infinitePi μ]
            (f.1 : (∀ n, Ω (σ n)) → ℝ) ∘ φ.symm :=
          Lp.coeFn_compMeasurePreserving f.1 hmp_inv
        have ham_map : AEMeasurable (f.1 : (∀ n, Ω (σ n)) → ℝ)
            ((Measure.infinitePi μ).map φ.symm) := by
          rw [hmp_inv.map_eq]; exact (Lp.aestronglyMeasurable f.1).aemeasurable
        rw [Measure.map_congr hcomp,
          ← AEMeasurable.map_map_of_aemeasurable ham_map hmp_inv.measurable.aemeasurable,
          hmp_inv.map_eq] }

end IndepSum

/-! ### Part 3: Bourgain–Rosenthal–Schechtman Spaces `R_α^p` (`α < ω₁`) -/

section BrsSpaces

open scoped Ordinal Cardinal

/-- Canonical bijection `ℕ ≃ {γ : Ordinal.{0} // γ < α}` for a countable limit ordinal `α < ω₁`. -/
def brsLimitEquiv (α : Ordinal.{0}) (hlim : Order.IsSuccLimit α) (hα : α < ω₁) :
    ℕ ≃ {γ : Ordinal.{0} // γ < α} := by
  let _ : Countable {γ : Ordinal.{0} // γ < α} :=
    Set.countable_coe_iff.mpr (Cardinal.countable_Iio_of_lt_omega_one hα)
  let _ : Infinite {γ : Ordinal.{0} // γ < α} :=
    Infinite.of_injective
      (fun n : ℕ ↦ ⟨(n : Ordinal.{0}), Ordinal.natCast_lt_of_isSuccLimit hlim n⟩)
      fun _ _ h ↦ Nat.cast_injective (congrArg Subtype.val h)
  exact Classical.choice nonempty_equiv_of_countable

/-- Canonical enumeration `ℕ → Ordinal.{0}` of `{γ : Ordinal.{0} // γ < α}` for countable limit
ordinals `α < ω₁` (defaulting to `0` otherwise). -/
def brsLimitIdx (α : Ordinal.{0}) (n : ℕ) : Ordinal.{0} := by
  classical
  exact if h : Order.IsSuccLimit α ∧ α < ω₁ then (brsLimitEquiv α h.1 h.2 n).1 else 0

private lemma brsLimitIdx_eq {α : Ordinal.{0}} (hlim : Order.IsSuccLimit α) (hα : α < ω₁)
    (n : ℕ) : brsLimitIdx α n = (brsLimitEquiv α hlim hα n).1 := by
  classical
  dsimp only [brsLimitIdx]
  split_ifs with h
  · rfl
  · exact absurd ⟨hlim, hα⟩ h

/-- Every index produced by `brsLimitIdx α n` lies strictly below `α` when `α < ω₁` is a limit
ordinal. -/
theorem brsLimitIdx_lt {α : Ordinal.{0}} (hlim : Order.IsSuccLimit α) (hα : α < ω₁) (n : ℕ) :
    brsLimitIdx α n < α := by
  rw [brsLimitIdx_eq hlim hα n]
  exact (brsLimitEquiv α hlim hα n).2

/-- `brsLimitIdx α` enumerates `{γ : Ordinal.{0} // γ < α}` bijectively for countable limit
ordinals `α < ω₁`. -/
theorem brsLimitIdx_bijective {α : Ordinal.{0}} (hlim : Order.IsSuccLimit α) (hα : α < ω₁) :
    Function.Bijective (fun n ↦ (⟨brsLimitIdx α n, brsLimitIdx_lt hlim hα n⟩ :
      {γ : Ordinal.{0} // γ < α})) := by
  have heq : (fun n ↦ (⟨brsLimitIdx α n, brsLimitIdx_lt hlim hα n⟩ :
      {γ : Ordinal.{0} // γ < α})) = brsLimitEquiv α hlim hα := by
    funext n; ext; exact brsLimitIdx_eq hlim hα n
  rw [heq]; exact (brsLimitEquiv α hlim hα).bijective

/-- Carrier packaging a sample space `Ω : Type`, a measurable space structure, and a probability
measure on `Ω`. -/
structure BrsCarrier where
  /-- Underlying sample space. -/
  Ω : Type
  /-- Measurable space structure on `Ω`. -/
  meas : MeasurableSpace Ω
  /-- Probability measure on `(Ω, meas)`. -/
  μ : @Measure Ω meas
  /-- Proof that `μ` is a probability measure. -/
  prob : @IsProbabilityMeasure Ω meas μ

/-- Base carrier `(Bool, ⊤, fairBoolMeasure)` at stage `0`. -/
@[expose]
def brsCarrierZero : BrsCarrier :=
  ⟨Bool, inferInstance, fairBoolMeasure, inferInstance⟩

/-- Successor carrier `(Ω × Bool, m × ⊤, μ.prod fairBoolMeasure)`. -/
@[expose]
def brsCarrierSucc (c : BrsCarrier) : BrsCarrier :=
  let _ := c.meas
  let _ := c.prob
  ⟨c.Ω × Bool, inferInstance, c.μ.prod fairBoolMeasure, inferInstance⟩

/-- Limit carrier `(Π n : ℕ, Ω_n, ..., Measure.infinitePi μ)`. -/
@[expose]
def brsCarrierPi (c : ℕ → BrsCarrier) : BrsCarrier :=
  let _ := fun n ↦ (c n).meas
  let _ := fun n ↦ (c n).prob
  ⟨∀ n : ℕ, (c n).Ω, inferInstance, Measure.infinitePi fun n ↦ (c n).μ, inferInstance⟩

/-- Transfinite recursive family of probability space carriers `BrsCarrier` for `R_α^p`. -/
def brsSpaceData (α : Ordinal.{0}) : BrsCarrier :=
  Ordinal.limitRecOn α
    brsCarrierZero
    (fun _ ih ↦ brsCarrierSucc ih)
    (fun o ho ih ↦
      if h : o < ω₁ then brsCarrierPi fun n ↦ ih (brsLimitIdx o n) (brsLimitIdx_lt ho h n)
      else brsCarrierZero)

/-- Base equation `brsSpaceData 0 = brsCarrierZero`. -/
theorem brsSpaceData_zero : brsSpaceData 0 = brsCarrierZero :=
  Ordinal.limitRecOn_zero _ _ _

/-- Successor equation `brsSpaceData (β + 1) = brsCarrierSucc (brsSpaceData β)`. -/
theorem brsSpaceData_succ (β : Ordinal.{0}) :
    brsSpaceData (β + 1) = brsCarrierSucc (brsSpaceData β) :=
  Ordinal.limitRecOn_add_one β _ _ _

/-- Successor equation `brsSpaceData (Order.succ β) = brsCarrierSucc (brsSpaceData β)`. -/
theorem brsSpaceData_orderSucc (β : Ordinal.{0}) :
    brsSpaceData (Order.succ β) = brsCarrierSucc (brsSpaceData β) := by
  rw [Order.succ_eq_add_one]; exact brsSpaceData_succ β

/-- Limit equation for `brsSpaceData` at a countable limit ordinal `α < ω₁`. -/
theorem brsSpaceData_limit {α : Ordinal.{0}} (hlim : Order.IsSuccLimit α) (hα : α < ω₁) :
    brsSpaceData α = brsCarrierPi fun n ↦ brsSpaceData (brsLimitIdx α n) := by
  rw [brsSpaceData, Ordinal.limitRecOn_limit _ _ _ _ hlim]
  simp only [hα, ↓reduceDIte]; rfl

/-- Sample space `Ω_α` of the Bourgain–Rosenthal–Schechtman space `R_α^p`. -/
@[expose]
def brsOmega (α : Ordinal.{0}) : Type := (brsSpaceData α).Ω

/-- Measurable space structure on `brsOmega α`. -/
@[instance_reducible, expose]
def brsMeas (α : Ordinal.{0}) : MeasurableSpace (brsOmega α) := (brsSpaceData α).meas

/-- Probability measure on `brsOmega α`. -/
@[expose]
def brsMeasure (α : Ordinal.{0}) : @Measure (brsOmega α) (brsMeas α) := (brsSpaceData α).μ

/-- Canonical measurable-space instance on `brsOmega α`. -/
@[instance_reducible]
instance instMeasurableSpace_brsOmega (α : Ordinal.{0}) : MeasurableSpace (brsOmega α) :=
  brsMeas α

/-- Canonical probability-measure instance on `brsMeasure α`. -/
instance instIsProbabilityMeasure_brsMeasure (α : Ordinal.{0}) :
    IsProbabilityMeasure (brsMeasure α) :=
  (brsSpaceData α).prob

/-- Transports a submodule along an equality of `BrsCarrier`s. -/
@[expose]
def brsTransportSubmodule {c₁ c₂ : BrsCarrier} (h : c₁ = c₂) (p : ℝ≥0∞)
    (X : Submodule ℝ (let _ := c₁.meas; Lp ℝ p c₁.μ)) :
    Submodule ℝ (let _ := c₂.meas; Lp ℝ p c₂.μ) := by subst h; exact X

private def brsTransportIso {c₁ c₂ : BrsCarrier} (h : c₁ = c₂) (p : ℝ≥0∞)
    (X : Submodule ℝ (let _ := c₁.meas; Lp ℝ p c₁.μ)) :
    @DistributionalIso c₁.Ω c₂.Ω c₁.meas c₂.meas c₁.μ c₂.μ p X
      (brsTransportSubmodule h p X) := by
  let _ := c₁.meas; let _ := c₂.meas; subst h; exact DistributionalIso.refl p X

private def brsTransportIsoSymm {c₁ c₂ : BrsCarrier} (h : c₁ = c₂) (p : ℝ≥0∞)
    (X : Submodule ℝ (let _ := c₁.meas; Lp ℝ p c₁.μ)) :
    @DistributionalIso c₂.Ω c₁.Ω c₂.meas c₁.meas c₂.μ c₁.μ p
      (brsTransportSubmodule h p X) X := by
  let _ := c₁.meas; let _ := c₂.meas; exact (brsTransportIso h p X).symm

private theorem brsTransportSubmodule_const_one_mem {c₁ c₂ : BrsCarrier} (h : c₁ = c₂)
    (p : ℝ≥0∞) (X : Submodule ℝ (let _ := c₁.meas; Lp ℝ p c₁.μ))
    (h1 : let _ := c₁.meas; let _ := c₁.prob
      (memLp_const (1 : ℝ)).toLp (fun _ : c₁.Ω ↦ (1 : ℝ)) ∈ X) :
    let _ := c₂.meas; let _ := c₂.prob
    (memLp_const (1 : ℝ)).toLp (fun _ : c₂.Ω ↦ (1 : ℝ)) ∈ brsTransportSubmodule h p X := by
  subst h; exact h1

private theorem brsTransportSubmodule_isClosed {c₁ c₂ : BrsCarrier} (h : c₁ = c₂)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (X : Submodule ℝ (let _ := c₁.meas; Lp ℝ p c₁.μ))
    (hX : IsClosed (X : Set (let _ := c₁.meas; Lp ℝ p c₁.μ))) :
    IsClosed (brsTransportSubmodule h p X : Set (let _ := c₂.meas; Lp ℝ p c₂.μ)) := by
  subst h; exact hX

/-- The Bourgain–Rosenthal–Schechtman space `R_α^p` (`α < ω₁`) as a closed submodule of
`Lp ℝ p (brsMeasure α)` (Definition 4.5 / `\label{defin of BRS Spaces}`). -/
def brsSubmodule (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : Ordinal.{0}) :
    Submodule ℝ (Lp ℝ p (brsMeasure α)) :=
  Ordinal.limitRecOn (motive := fun γ ↦ Submodule ℝ (Lp ℝ p (brsMeasure γ))) α
    (Submodule.span ℝ {(memLp_const (1 : ℝ)).toLp (fun _ : brsOmega 0 ↦ (1 : ℝ))})
    (fun β ih ↦
      brsTransportSubmodule (brsSpaceData_succ β).symm p (disjointSum p (brsMeasure β) ih))
    (fun o ho ih ↦
      if h : o < ω₁ then
        brsTransportSubmodule (brsSpaceData_limit ho h).symm p
          (indepSum p (fun n ↦ brsMeasure (brsLimitIdx o n))
            (fun n ↦ ih (brsLimitIdx o n) (brsLimitIdx_lt ho h n)))
      else
        Submodule.span ℝ {(memLp_const (1 : ℝ)).toLp (fun _ : brsOmega o ↦ (1 : ℝ))})

/-- Unfolding equation for `brsSubmodule` at `α = 0`: `R_0^p = span {1}`. -/
theorem brsSubmodule_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    brsSubmodule p 0 =
      Submodule.span ℝ {(memLp_const (1 : ℝ)).toLp (fun _ : brsOmega 0 ↦ (1 : ℝ))} :=
  Ordinal.limitRecOn_zero _ _ _

/-- Unfolding equation for `brsSubmodule` at a successor ordinal `β + 1`. -/
theorem brsSubmodule_succ (p : ℝ≥0∞) [Fact (1 ≤ p)] (β : Ordinal.{0}) :
    brsSubmodule p (β + 1) =
      brsTransportSubmodule (brsSpaceData_succ β).symm p
        (disjointSum p (brsMeasure β) (brsSubmodule p β)) :=
  Ordinal.limitRecOn_add_one β _ _ _

/-- Unfolding equation for `brsSubmodule` at `Order.succ β`. -/
theorem brsSubmodule_orderSucc (p : ℝ≥0∞) [Fact (1 ≤ p)] (β : Ordinal.{0}) :
    brsSubmodule p (Order.succ β) =
      brsTransportSubmodule (brsSpaceData_orderSucc β).symm p
        (disjointSum p (brsMeasure β) (brsSubmodule p β)) := by
  have h : Order.succ β = β + 1 := Order.succ_eq_add_one β
  cases h; exact brsSubmodule_succ p β

/-- Unfolding equation for `brsSubmodule` at a countable limit ordinal `α < ω₁`. -/
theorem brsSubmodule_limit (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : Ordinal.{0}}
    (hlim : Order.IsSuccLimit α) (hα : α < ω₁) :
    brsSubmodule p α =
      brsTransportSubmodule (brsSpaceData_limit hlim hα).symm p
        (indepSum p (fun n ↦ brsMeasure (brsLimitIdx α n))
          (fun n ↦ brsSubmodule p (brsLimitIdx α n))) :=
  (Ordinal.limitRecOn_limit _ _ _ _ hlim).trans (dite_eq_left_of_eq_true (eq_true hα))

private lemma brsSubmodule_limit_ge (p : ℝ≥0∞) [Fact (1 ≤ p)] {o : Ordinal.{0}}
    (ho : Order.IsSuccLimit o) (h : ¬ o < ω₁) :
    brsSubmodule p o =
      Submodule.span ℝ {(memLp_const (1 : ℝ)).toLp (fun _ : brsOmega o ↦ (1 : ℝ))} :=
  (Ordinal.limitRecOn_limit _ _ _ _ ho).trans (dite_eq_right_of_eq_false (eq_false h))

/-- Canonical distributional isomorphism between `brsSubmodule p 0` and the constant subspace of
`Lp ℝ p fairBoolMeasure`. -/
def brsSubmoduleZeroIso (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    DistributionalIso p (brsSubmodule p 0)
      (Submodule.span ℝ
        {(memLp_const (1 : ℝ) (μ := fairBoolMeasure)).toLp (fun _ : Bool ↦ (1 : ℝ))}) := by
  have h1 := brsTransportIso brsSpaceData_zero p (brsSubmodule p 0)
  have heq : brsTransportSubmodule brsSpaceData_zero p (brsSubmodule p 0) =
      Submodule.span ℝ
        {(memLp_const (1 : ℝ) (μ := fairBoolMeasure)).toLp (fun _ : Bool ↦ (1 : ℝ))} := by
    rw [brsSubmodule_zero]
    have hgen : ∀ {c₁ c₂ : BrsCarrier} (h : c₁ = c₂),
        let _ := c₁.meas; let _ := c₁.prob; let _ := c₂.meas; let _ := c₂.prob
        brsTransportSubmodule h p
          (Submodule.span ℝ {(memLp_const (1 : ℝ)).toLp (fun _ : c₁.Ω ↦ (1 : ℝ))}) =
          Submodule.span ℝ {(memLp_const (1 : ℝ)).toLp (fun _ : c₂.Ω ↦ (1 : ℝ))} := by
      intro c₁ c₂ h; subst h; rfl
    exact hgen brsSpaceData_zero
  exact heq ▸ h1

/-- Canonical distributional isomorphism between `brsSubmodule p (β + 1)` and
`disjointSum p (brsMeasure β) (brsSubmodule p β)`. -/
def brsSubmoduleSuccIso (p : ℝ≥0∞) [Fact (1 ≤ p)] (β : Ordinal.{0}) :
    DistributionalIso p (brsSubmodule p (β + 1))
      (disjointSum p (brsMeasure β) (brsSubmodule p β)) :=
  (brsSubmodule_succ p β).symm ▸
    brsTransportIsoSymm (brsSpaceData_succ β).symm p
      (disjointSum p (brsMeasure β) (brsSubmodule p β))

/-- Canonical distributional isomorphism between `brsSubmodule p α` (for a countable limit ordinal
`α < ω₁`) and `indepSum p (fun n ↦ brsMeasure (brsLimitIdx α n)) (fun n ↦ brsSubmodule p ...)`. -/
def brsSubmoduleLimitIso (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : Ordinal.{0}}
    (hlim : Order.IsSuccLimit α) (hα : α < ω₁) :
    DistributionalIso p (brsSubmodule p α)
      (indepSum p (fun n ↦ brsMeasure (brsLimitIdx α n))
        (fun n ↦ brsSubmodule p (brsLimitIdx α n))) :=
  (brsSubmodule_limit p hlim hα).symm ▸
    brsTransportIsoSymm (brsSpaceData_limit hlim hα).symm p
      (indepSum p (fun n ↦ brsMeasure (brsLimitIdx α n))
        (fun n ↦ brsSubmodule p (brsLimitIdx α n)))

/-- Every `brsSubmodule p α` contains the constant function `1`. -/
theorem const_one_mem_brsSubmodule (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : Ordinal.{0}) :
    (memLp_const (1 : ℝ)).toLp (fun _ : brsOmega α ↦ (1 : ℝ)) ∈ brsSubmodule p α := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [brsSubmodule_zero]; exact Submodule.subset_span (Set.mem_singleton _)
  | add_one β ih =>
    rw [brsSubmodule_succ]
    exact brsTransportSubmodule_const_one_mem (brsSpaceData_succ β).symm p _
      (const_one_mem_disjointSum p (brsMeasure β) ih)
  | limit o ho ih =>
    by_cases h : o < ω₁
    · rw [brsSubmodule_limit p ho h]
      exact brsTransportSubmodule_const_one_mem (brsSpaceData_limit ho h).symm p _
        (const_one_mem_indepSum p (fun n ↦ brsMeasure (brsLimitIdx o n))
          (fun n ↦ brsSubmodule p (brsLimitIdx o n))
          ⟨0, ih (brsLimitIdx o 0) (brsLimitIdx_lt ho h 0)⟩)
    · rw [brsSubmodule_limit_ge p ho h]; exact Submodule.subset_span (Set.mem_singleton _)

/-- Every `brsSubmodule p α` is a closed subspace of `Lp ℝ p (brsMeasure α)`. -/
theorem isClosed_brsSubmodule (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : Ordinal.{0}) :
    IsClosed (brsSubmodule p α : Set (Lp ℝ p (brsMeasure α))) := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [brsSubmodule_zero]; exact Submodule.isClosed_of_finiteDimensional _
  | add_one β ih =>
    rw [brsSubmodule_succ]
    exact brsTransportSubmodule_isClosed (brsSpaceData_succ β).symm p _
      (isClosed_disjointSum p (brsMeasure β) ih)
  | limit o ho _ =>
    by_cases h : o < ω₁
    · rw [brsSubmodule_limit p ho h]
      exact brsTransportSubmodule_isClosed (brsSpaceData_limit ho h).symm p _
        (isClosed_indepSum p (fun n ↦ brsMeasure (brsLimitIdx o n))
          (fun n ↦ brsSubmodule p (brsLimitIdx o n)))
    · rw [brsSubmodule_limit_ge p ho h]; exact Submodule.isClosed_of_finiteDimensional _

end BrsSpaces

end Papers.arxiv_2401_09583.BRS

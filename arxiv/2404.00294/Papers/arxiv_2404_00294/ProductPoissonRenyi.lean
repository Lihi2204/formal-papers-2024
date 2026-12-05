module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, "Information Divergences and
   Likelihood Ratios of Poisson Processes and Point Patterns", arXiv:2404.00294 (v2),
   https://arxiv.org/abs/2404.00294, DOI: https://doi.org/10.1109/tit.2024.3472448. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2404_00294.DensityBijections

import PaperLib.InformationTheory.Renyi.DataProcessing
import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Product Rényi Tensorization, Tsallis Integrand, and Scalar Poisson Rényi Closed Forms

Finite and countable infinite-product Rényi divergence tensorization, the scalar Tsallis integrand,
and exact scalar Poisson Rényi divergence closed forms for Lasse Leskelä, *"Information divergences
and likelihood ratios of Poisson processes and point patterns"*
(`MemoWithLeftovers-v2.01-clean.tex`, `arXiv:2404.00294v2`,
Sections 3.1 and 7.1).

## Main declarations

* **Product Rényi additivity**: `renyiDiv_pi`, `renyiDiv_infinitePi`.
* **Tsallis integrand & Poisson Rényi closed forms**: `tsallisIntegrand`, `tsallisIntegrand_def`,
  `tsallisIntegrand_zero`, `tsallisIntegrand_one`, `tsallisIntegrand_of_lt_one`,
  `tsallisIntegrand_of_one_lt`, `tsallisIntegrand_half`, `tsallisIntegrand_self`,
  `tsallisReal_nonneg_of_lt_one`, `tsallisReal_nonneg_of_one_lt`, `tsallisKLReal_nonneg`,
  `measurable_tsallisIntegrand`, `tsallisIntegrand_mul`, `renyiDiv_poissonMeasure`,
  `renyiDiv_poissonMeasure_mul`.

## Source correspondence

In `MemoWithLeftovers-v2.01-clean.tex` (`arXiv:2404.00294v2`):
* Section 7.5 product tensorization (`lines 2591–2638`): `renyiDiv_pi`, `renyiDiv_infinitePi`.
* `\label{eq:Tsallis}`, `\label{the:RenyiPoisson}` (Lemma 7.1, `lines 391–403`, `1694–1739`):
  `tsallisIntegrand`, `tsallisIntegrand_half`, `measurable_tsallisIntegrand`,
  `tsallisIntegrand_mul`, `renyiDiv_poissonMeasure`, `renyiDiv_poissonMeasure_mul`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_00294

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal NNReal Topology Nat


private lemma isFiniteMeasure_map_of_measurable {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] {f : A → B} (μ : Measure A) [IsFiniteMeasure μ] (hf : Measurable f) :
    IsFiniteMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf .univ]; exact measure_lt_top μ _⟩

/-! ### 4. Finite and countable infinite product Rényi divergence additivity -/

section ProductAdditivity

private lemma renyiDiv_pi_fin :
    ∀ (n : ℕ) {Y : Fin n → Type*} [∀ i, MeasurableSpace (Y i)]
      (P Q : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (P i)]
      [∀ i, IsProbabilityMeasure (Q i)] (α : ℝ≥0∞),
      renyiDiv α (Measure.pi P) (Measure.pi Q) = ∑ i : Fin n, renyiDiv α (P i) (Q i)
  | 0, Y, _, P, Q, _, _, α => by
    have hPQ : Measure.pi P = Measure.pi Q := by
      ext s _; rcases s.eq_empty_or_nonempty with rfl | hs
      · simp
      · rw [Subsingleton.eq_univ_of_nonempty hs, measure_univ, measure_univ]
    simp [hPQ]
  | n + 1, Y, _, P, Q, _, _, α => by
    let e := MeasurableEquiv.piFinSuccAbove Y 0
    rw [← renyiDiv_map_measurableEquiv α e, (measurePreserving_piFinSuccAbove P 0).map_eq,
      (measurePreserving_piFinSuccAbove Q 0).map_eq, renyiDiv_prod, Fin.sum_univ_succ,
      renyiDiv_pi_fin n]; rfl

/-- **Finite product additivity of extended-order Rényi divergence**: for finite families of
probability measures `P, Q : ∀ i : ι, Measure (Y i)` and any `α : ℝ≥0∞`,
`renyiDiv α (Measure.pi P) (Measure.pi Q) = ∑ i : ι, renyiDiv α (P i) (Q i)`. -/
theorem renyiDiv_pi {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    (P Q : ∀ i, Measure (Y i)) [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] (α : ℝ≥0∞) :
    renyiDiv α (Measure.pi P) (Measure.pi Q) = ∑ i : ι, renyiDiv α (P i) (Q i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let em : (∀ k : Fin (Fintype.card ι), Y (e k)) ≃ᵐ (∀ i : ι, Y i) :=
    MeasurableEquiv.piCongrLeft Y e
  rw [← Measure.pi_map_piCongrLeft e (μ := P), ← Measure.pi_map_piCongrLeft e (μ := Q)]
  change renyiDiv α ((Measure.pi fun k ↦ P (e k)).map em)
    ((Measure.pi fun k ↦ Q (e k)).map em) = _
  rw [renyiDiv_map_measurableEquiv α em, renyiDiv_pi_fin,
    Equiv.sum_comp e (fun i ↦ renyiDiv α (P i) (Q i))]

private noncomputable def supercritRatio (r : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  if p.1 ≤ 0 then 0 else if p.2 ≤ 0 then ∞ else ENNReal.ofReal (p.1 ^ r / p.2 ^ (r - 1))

private lemma measurable_supercritRatio (r : ℝ) : Measurable (supercritRatio r) := by
  unfold supercritRatio
  refine Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const
    (by fun_prop)

private lemma supercritRatio_le_liminf {r : ℝ} (hr : 1 < r) {u v : ℝ} {useq vseq : ℕ → ℝ}
    (hu : Tendsto useq atTop (𝓝 u)) (hv : Tendsto vseq atTop (𝓝 v)) (hv_nn : ∀ n, 0 ≤ vseq n) :
    supercritRatio r (u, v) ≤ liminf (fun n ↦ supercritRatio r (useq n, vseq n)) atTop := by
  have hv_lim_nn : 0 ≤ v := ge_of_tendsto' hv hv_nn
  conv_lhs => unfold supercritRatio
  split_ifs with hu0 hv0
  · exact bot_le
  · have hu_pos : 0 < u := not_le.1 hu0
    have hv_eq0 : v = 0 := le_antisymm hv0 hv_lim_nn
    have h_top : Tendsto (fun n ↦ supercritRatio r (useq n, vseq n)) atTop (𝓝 ∞) := by
      refine ENNReal.tendsto_nhds_top fun m ↦ ?_
      have hu_half := hu.eventually (Ici_mem_nhds (half_lt_self hu_pos))
      have hr1 : 0 < r - 1 := sub_pos.2 hr
      have hv_pow0 : Tendsto (fun n ↦ vseq n ^ (r - 1)) atTop (𝓝 0) := by
        simpa [hv_eq0, Real.zero_rpow hr1.ne'] using hv.rpow_const (.inr hr1.le)
      let C : ℝ := (u / 2) ^ r
      have hC_pos : 0 < C := Real.rpow_pos_of_pos (half_pos hu_pos) r
      have hv_small : ∀ᶠ n in atTop, vseq n ^ (r - 1) < C / ((m : ℝ) + 1) :=
        hv_pow0.eventually (Iio_mem_nhds (by positivity))
      filter_upwards [hu_half, hv_small] with n hun hvn
      have hun_pos : 0 < useq n := (half_pos hu_pos).trans_le hun
      unfold supercritRatio; rw [ite_eq_right (not_le.2 hun_pos)]
      split_ifs with hvn0
      · exact ENNReal.natCast_lt_top m
      · have hvn_pos : 0 < vseq n := not_le.1 hvn0
        have hvpow_pos : 0 < vseq n ^ (r - 1) := Real.rpow_pos_of_pos hvn_pos _
        have h1 : ((m : ℝ) + 1) * vseq n ^ (r - 1) < C :=
          (lt_div_iff₀' (by positivity : (0 : ℝ) < (m : ℝ) + 1)).1 hvn
        have h2 : C ≤ useq n ^ r :=
          Real.rpow_le_rpow (half_pos hu_pos).le hun (zero_lt_one.trans hr).le
        have hdiv : (m : ℝ) + 1 < useq n ^ r / vseq n ^ (r - 1) :=
          (lt_div_iff₀ hvpow_pos).2 (h1.trans_le h2)
        rw [← ENNReal.ofReal_natCast m]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
    rw [h_top.liminf_eq]
  · have hu_pos : 0 < u := not_le.1 hu0
    have hv_pos : 0 < v := not_le.1 hv0
    have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 ^ r / p.2 ^ (r - 1))) (u, v) :=
      ENNReal.continuous_ofReal.continuousAt.comp
        ((continuousAt_fst.rpow continuousAt_const (.inl hu_pos.ne')).div
          (continuousAt_snd.rpow continuousAt_const (.inl hv_pos.ne'))
          (Real.rpow_pos_of_pos hv_pos _).ne')
    have hlim : Tendsto (fun n ↦ supercritRatio r (useq n, vseq n)) atTop
        (𝓝 (ENNReal.ofReal (u ^ r / v ^ (r - 1)))) := by
      refine (hcont.tendsto.comp (hu.prodMk_nhds hv)).congr' ?_
      filter_upwards [hu.eventually (Ioi_mem_nhds hu_pos),
        hv.eventually (Ioi_mem_nhds hv_pos)] with n hun hvn
      dsimp only [Function.comp_apply]; unfold supercritRatio; dsimp only
      rw [ite_eq_right (not_le.2 hun), ite_eq_right (not_le.2 hvn)]
    rw [hlim.liminf_eq]

private lemma lintegral_supercritRatio_eq_hellingerIntegral {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {r : ℝ} (hr : 1 < r) :
    ∫⁻ y, supercritRatio r ((μ.rnDeriv (μ + ν) y).toReal, (ν.rnDeriv (μ + ν) y).toReal)
      ∂(μ + ν) = hellingerIntegral r μ ν := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hμM : μ ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right ν
  have hνM : ν ≪ μ + ν := Measure.AbsolutelyContinuous.rfl.add_right' μ
  by_cases hμν : μ ≪ ν
  · rw [hellingerIntegral_of_one_lt_of_ac hr hμν,
      ← lintegral_rnDeriv_mul hνM ((Measure.measurable_rnDeriv μ ν).pow_const r).aemeasurable]
    have hmul : μ.rnDeriv (μ + ν) =ᵐ[μ + ν] fun y ↦ μ.rnDeriv ν y * ν.rnDeriv (μ + ν) y := by
      have h1 := Measure.rnDeriv_withDensity_left_of_absolutelyContinuous hνM
        (Measure.measurable_rnDeriv μ ν).aemeasurable
      rwa [Measure.withDensity_rnDeriv_eq μ ν hμν] at h1
    have htop_μν : ∀ᵐ y ∂(μ + ν), ν.rnDeriv (μ + ν) y ≠ 0 → μ.rnDeriv ν y ≠ ∞ := by
      have hν0 : ν {y | μ.rnDeriv ν y = ∞} = 0 := by
        simpa only [Classical.not_not] using ae_iff.1 (Measure.rnDeriv_ne_top μ ν)
      have hZ : MeasurableSet {y | μ.rnDeriv ν y = ∞} :=
        measurableSet_eq_fun (Measure.measurable_rnDeriv μ ν) measurable_const
      have hν0' : (μ + ν).withDensity (ν.rnDeriv (μ + ν)) {y | μ.rnDeriv ν y = ∞} = 0 := by
        rwa [Measure.withDensity_rnDeriv_eq ν (μ + ν) hνM]
      rw [withDensity_measure_eq_zero_iff (Measure.measurable_rnDeriv ν (μ + ν)) hZ] at hν0'
      rw [ae_iff]
      refine measure_mono_null (fun y hy ↦ ?_) hν0'
      push Not at hy; exact ⟨pos_iff_ne_zero.2 hy.1, hy.2⟩
    refine lintegral_congr_ae ?_
    filter_upwards [hmul, Measure.rnDeriv_ne_top μ (μ + ν), Measure.rnDeriv_ne_top ν (μ + ν),
      htop_μν] with y hmy hμ_top hν_top hμν_top
    rcases eq_or_ne (ν.rnDeriv (μ + ν) y) 0 with hν0 | hν0
    · have hμ0 : μ.rnDeriv (μ + ν) y = 0 := by simp [hmy, hν0]
      simp [supercritRatio, hμ0, hν0]
    · have h_rn_top : μ.rnDeriv ν y ≠ ∞ := hμν_top hν0
      have hv_pos : 0 < (ν.rnDeriv (μ + ν) y).toReal := ENNReal.toReal_pos hν0 hν_top
      rcases eq_or_ne (μ.rnDeriv ν y) 0 with h0 | h0
      · have hμ0 : μ.rnDeriv (μ + ν) y = 0 := by simp [hmy, h0]
        simp [supercritRatio, hμ0, h0, ENNReal.zero_rpow_of_pos hr0]
      · have hw_pos : 0 < (μ.rnDeriv ν y).toReal := ENNReal.toReal_pos h0 h_rn_top
        have hu_eq : (μ.rnDeriv (μ + ν) y).toReal =
            (μ.rnDeriv ν y).toReal * (ν.rnDeriv (μ + ν) y).toReal := by
          rw [hmy, ENNReal.toReal_mul]
        have hu_pos : 0 < (μ.rnDeriv (μ + ν) y).toReal := hu_eq ▸ mul_pos hw_pos hv_pos
        unfold supercritRatio; dsimp only
        rw [ite_eq_right (not_le.2 hu_pos), ite_eq_right (not_le.2 hv_pos), hu_eq,
          Real.mul_rpow hw_pos.le hv_pos.le, mul_div_assoc, ← Real.rpow_sub hv_pos,
          sub_sub_cancel, Real.rpow_one, mul_comm, ENNReal.ofReal_mul hv_pos.le,
          ENNReal.ofReal_toReal hν_top, ← ENNReal.ofReal_rpow_of_pos hw_pos,
          ENNReal.ofReal_toReal h_rn_top]
  · rw [hellingerIntegral_of_one_lt_of_not_ac hr hμν]
    have hnot_ac_wd : ¬ (μ + ν).withDensity (μ.rnDeriv (μ + ν)) ≪
        (μ + ν).withDensity (ν.rnDeriv (μ + ν)) := by
      rwa [Measure.withDensity_rnDeriv_eq μ (μ + ν) hμM,
        Measure.withDensity_rnDeriv_eq ν (μ + ν) hνM]
    have hM_pos : (μ + ν) {y | 0 < μ.rnDeriv (μ + ν) y ∧ ν.rnDeriv (μ + ν) y = 0} ≠ 0 :=
      mt (withDensity_absolutelyContinuous_iff_ref_null
        (Measure.measurable_rnDeriv μ (μ + ν)) (Measure.measurable_rnDeriv ν (μ + ν))).2 hnot_ac_wd
    let E : Set Y :=
      {y | 0 < μ.rnDeriv (μ + ν) y ∧ μ.rnDeriv (μ + ν) y ≠ ∞ ∧ ν.rnDeriv (μ + ν) y = 0}
    have hE_meas : MeasurableSet E :=
      (measurableSet_lt measurable_const (Measure.measurable_rnDeriv μ (μ + ν))).inter
        ((measurableSet_eq_fun (Measure.measurable_rnDeriv μ (μ + ν)) measurable_const).compl.inter
          (measurableSet_eq_fun (Measure.measurable_rnDeriv ν (μ + ν)) measurable_const))
    have hME_pos : (μ + ν) E ≠ 0 := fun hME0 ↦ hM_pos <| by
      have htop0 : (μ + ν) {y | μ.rnDeriv (μ + ν) y = ∞} = 0 := by
        simpa only [Classical.not_not] using ae_iff.1 (Measure.rnDeriv_ne_top μ (μ + ν))
      have hsub : {y | 0 < μ.rnDeriv (μ + ν) y ∧ ν.rnDeriv (μ + ν) y = 0} ⊆
          E ∪ {y | μ.rnDeriv (μ + ν) y = ∞} := fun y ⟨h1, h2⟩ ↦ by
        by_cases h3 : μ.rnDeriv (μ + ν) y = ∞; exacts [Or.inr h3, Or.inl ⟨h1, h3, h2⟩]
      exact measure_mono_null hsub (measure_union_null hME0 htop0)
    have htop_on_E : ∀ y ∈ E,
        supercritRatio r ((μ.rnDeriv (μ + ν) y).toReal, (ν.rnDeriv (μ + ν) y).toReal) = ∞ := by
      rintro y ⟨hμ_pos, hμ_top, hν0⟩
      have hu_pos : 0 < (μ.rnDeriv (μ + ν) y).toReal := ENNReal.toReal_pos hμ_pos.ne' hμ_top
      unfold supercritRatio; dsimp only
      rw [ite_eq_right (not_le.2 hu_pos), hν0, ENNReal.toReal_zero, ite_eq_left le_rfl]
    rw [← top_le_iff]
    calc
      ∞ = ∞ * (μ + ν) E := (ENNReal.top_mul hME_pos).symm
      _ = ∫⁻ _ in E, ∞ ∂(μ + ν) := (setLIntegral_const E ∞).symm
      _ = ∫⁻ y in E, supercritRatio r
            ((μ.rnDeriv (μ + ν) y).toReal, (ν.rnDeriv (μ + ν) y).toReal) ∂(μ + ν) :=
          setLIntegral_congr_fun hE_meas fun y hy ↦ (htop_on_E y hy).symm
      _ ≤ ∫⁻ y, supercritRatio r
            ((μ.rnDeriv (μ + ν) y).toReal, (ν.rnDeriv (μ + ν) y).toReal) ∂(μ + ν) :=
          setLIntegral_le_lintegral E _

private lemma isProbabilityMeasure_map_of_measurable {Y Z : Type*} [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure Y) [IsProbabilityMeasure μ] {g : Y → Z} (hg : Measurable g) :
    IsProbabilityMeasure (μ.map g) :=
  ⟨by rw [Measure.map_apply hg .univ, Set.preimage_univ, measure_univ]⟩

private lemma lintegral_ofReal_rnDeriv_rpow_eq_hellingerIntegral {Y : Type*} [MeasurableSpace Y]
    (μ ν ρ : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite ρ]
    (hν : ν ≪ ρ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫⁻ y, ENNReal.ofReal ((μ.rnDeriv ρ y).toReal ^ r * (ν.rnDeriv ρ y).toReal ^ (1 - r)) ∂ρ =
      hellingerIntegral r μ ν := by
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  rw [hellingerIntegral_eq_lintegral_rnDeriv_mul (ρ := ρ) hν hr0 hr1]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_ne_top μ ρ, Measure.rnDeriv_ne_top ν ρ] with y hp_top hq_top
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr0.le,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg h1r.le,
    ENNReal.ofReal_toReal hp_top, ENNReal.ofReal_toReal hq_top]

private lemma renyiDiv_eq_of_lt_one {Y : Type*} [MeasurableSpace Y] (μ ν : Measure Y)
    {β : ℝ≥0∞} (hβ0 : 0 < β) (hβ1 : β < 1) :
    renyiDiv β μ ν = ENNReal.ofReal (1 - β.toReal)⁻¹ *
      (-ENNReal.log (hellingerIntegral β.toReal μ ν)).toENNReal := by
  have hβtop : β ≠ ∞ := (hβ1.trans ENNReal.one_lt_top).ne
  have h1r : 0 < 1 - β.toReal :=
    sub_pos.2 (by simpa using (ENNReal.toReal_lt_toReal hβtop ENNReal.one_ne_top).2 hβ1)
  rw [renyiDiv_of_ne hβ0.ne' hβ1.ne hβtop,
    show ((β.toReal - 1)⁻¹ : ℝ) = -((1 - β.toReal)⁻¹ : ℝ) by rw [← inv_neg, neg_sub],
    EReal.coe_neg, neg_mul, ← mul_neg,
    EReal.toENNReal_mul (EReal.coe_nonneg.2 (inv_pos.2 h1r).le), EReal.real_coe_toENNReal]

private lemma ae_tendsto_prefix_rnDeriv {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (P Q : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (P n)]
    [∀ n, IsProbabilityMeasure (Q n)] :
    ∀ᵐ ω ∂(Measure.infinitePi P + Measure.infinitePi Q),
      Tendsto (fun N ↦
        ((((Measure.infinitePi P).map (Finset.restrict (π := X) (Finset.range N))).rnDeriv
          ((Measure.infinitePi P + Measure.infinitePi Q).map
            (Finset.restrict (π := X) (Finset.range N)))
          (Finset.restrict (π := X) (Finset.range N) ω)).toReal))
        atTop (𝓝 (((Measure.infinitePi P).rnDeriv
          (Measure.infinitePi P + Measure.infinitePi Q) ω).toReal)) := by
  let P_inf := Measure.infinitePi P
  let Q_inf := Measure.infinitePi Q
  let M := P_inf + Q_inf
  let ℱ : Filtration ℕ (MeasurableSpace.pi (m := fun n ↦ inferInstance)) :=
    { seq := fun N ↦ Filtration.piFinset (X := X) (Finset.range N)
      mono' := fun m n hmn ↦ Filtration.piFinset.mono (Finset.range_mono hmn)
      le' := fun N ↦ Filtration.piFinset.le (Finset.range N) }
  have hℱ_sup : (⨆ N : ℕ, ℱ N) = MeasurableSpace.pi := by
    refine le_antisymm (iSup_le fun N ↦ ℱ.le N) (iSup_le fun n ↦ ?_)
    refine le_iSup_of_le (n + 1) ?_
    let idx : Finset.range (n + 1) := ⟨n, Finset.mem_range.2 (Nat.lt_succ_self n)⟩
    have heval : (fun b : ∀ k, X k ↦ b n) =
        Function.eval idx ∘ Finset.restrict (π := X) (Finset.range (n + 1)) := rfl
    rw [heval, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply idx).comap_le
  let p : (∀ n, X n) → ℝ := fun ω ↦ (P_inf.rnDeriv M ω).toReal
  have hp_int : Integrable p M := Measure.integrable_toReal_rnDeriv
  have hp_sm : StronglyMeasurable[⨆ N, ℱ N] p := by
    rw [hℱ_sup]; exact (Measure.measurable_rnDeriv P_inf M).ennreal_toReal.stronglyMeasurable
  have hcond_lim := hp_int.tendsto_ae_condExp hp_sm
  have hP_ac : P_inf ≪ M := Measure.AbsolutelyContinuous.rfl.add_right Q_inf
  have hae_eq : ∀ᵐ ω ∂M, ∀ N : ℕ,
      (((P_inf.map (Finset.restrict (π := X) (Finset.range N))).rnDeriv
        (M.map (Finset.restrict (π := X) (Finset.range N)))
        (Finset.restrict (π := X) (Finset.range N) ω)).toReal) = M[p | ℱ N] ω := by
    refine ae_all_iff.2 fun N ↦ ?_
    let gN := Finset.restrict (π := X) (Finset.range N)
    have hgN : Measurable gN := Finset.measurable_restrict (Finset.range N)
    have : IsFiniteMeasure (M.map gN) := isFiniteMeasure_map_of_measurable M hgN
    exact toReal_rnDeriv_map hP_ac hgN
  filter_upwards [hae_eq, hcond_lim] with ω hω_eq hω_lim
  exact hω_lim.congr fun N ↦ (hω_eq N).symm

private lemma renyiDiv_map_restrict_infinitePi {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (P Q : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (P n)]
    [∀ n, IsProbabilityMeasure (Q n)] (β : ℝ≥0∞) (N : ℕ) :
    renyiDiv β ((Measure.infinitePi P).map (Finset.restrict (π := X) (Finset.range N)))
      ((Measure.infinitePi Q).map (Finset.restrict (π := X) (Finset.range N))) =
        ∑ n ∈ Finset.range N, renyiDiv β (P n) (Q n) := by
  rw [Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict, renyiDiv_pi,
    Finset.sum_coe_sort (Finset.range N) (fun n ↦ renyiDiv β (P n) (Q n))]

private lemma tsum_renyiDiv_le_infinitePi {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (P Q : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (P n)]
    [∀ n, IsProbabilityMeasure (Q n)] (β : ℝ≥0∞) :
    ∑' n, renyiDiv β (P n) (Q n) ≤ renyiDiv β (Measure.infinitePi P) (Measure.infinitePi Q) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun N ↦ renyiDiv_map_restrict_infinitePi P Q β N ▸
    renyiDiv_map_le β (Finset.measurable_restrict (Finset.range N))

private lemma renyiDiv_infinitePi_of_lt_one {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (P Q : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (P n)]
    [∀ n, IsProbabilityMeasure (Q n)] {β : ℝ≥0∞} (hβ0 : 0 < β) (hβ1 : β < 1) :
    renyiDiv β (Measure.infinitePi P) (Measure.infinitePi Q) = ∑' n, renyiDiv β (P n) (Q n) := by
  let P_inf := Measure.infinitePi P
  let Q_inf := Measure.infinitePi Q
  let M := P_inf + Q_inf
  let res (N : ℕ) := Finset.restrict (π := X) (Finset.range N)
  have hres_meas : ∀ N, Measurable (res N) := fun N ↦ Finset.measurable_restrict (Finset.range N)
  have hβtop : β ≠ ∞ := (hβ1.trans ENNReal.one_lt_top).ne
  let r : ℝ := β.toReal
  have hr0 : 0 < r := ENNReal.toReal_pos hβ0.ne' hβtop
  have hr1 : r < 1 := by simpa [r] using (ENNReal.toReal_lt_toReal hβtop ENNReal.one_ne_top).2 hβ1
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  let F : ℕ → (∀ n, X n) → ℝ≥0∞ := fun N ω ↦ ENNReal.ofReal
    ((((P_inf.map (res N)).rnDeriv (M.map (res N)) (res N ω)).toReal) ^ r *
      (((Q_inf.map (res N)).rnDeriv (M.map (res N)) (res N ω)).toReal) ^ (1 - r))
  let f_lim : (∀ n, X n) → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal ((P_inf.rnDeriv M ω).toReal ^ r * (Q_inf.rnDeriv M ω).toReal ^ (1 - r))
  have hF_meas : ∀ N, AEMeasurable (F N) M :=
    fun N ↦ (by dsimp [F]; fun_prop : Measurable _).aemeasurable
  have hF_bound : ∀ N, ∀ᵐ ω ∂M, F N ω ≤ 1 := fun N ↦ by
    have : IsFiniteMeasure (M.map (res N)) := isFiniteMeasure_map_of_measurable M (hres_meas N)
    have hP_le1 : ∀ᵐ ω ∂M, ((P_inf.map (res N)).rnDeriv (M.map (res N)) (res N ω)) ≤ 1 :=
      ae_of_ae_map (hres_meas N).aemeasurable (Measure.rnDeriv_le_one_of_le
        (by rw [Measure.map_add P_inf Q_inf (hres_meas N)]; exact Measure.le_add_right le_rfl))
    have hQ_le1 : ∀ᵐ ω ∂M, ((Q_inf.map (res N)).rnDeriv (M.map (res N)) (res N ω)) ≤ 1 :=
      ae_of_ae_map (hres_meas N).aemeasurable (Measure.rnDeriv_le_one_of_le
        (by rw [Measure.map_add P_inf Q_inf (hres_meas N)]; exact Measure.le_add_left le_rfl))
    filter_upwards [hP_le1, hQ_le1] with ω hp1 hq1
    have ha1 := Real.rpow_le_one ENNReal.toReal_nonneg
      (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp1) hr0.le
    have hb1 := Real.rpow_le_one ENNReal.toReal_nonneg
      (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hq1) h1r.le
    have hb0 : 0 ≤ (((Q_inf.map (res N)).rnDeriv (M.map (res N)) (res N ω)).toReal) ^ (1 - r) :=
      Real.rpow_nonneg ENNReal.toReal_nonneg (1 - r)
    dsimp [F]; rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have hF_tendsto : ∀ᵐ ω ∂M, Tendsto (fun N ↦ F N ω) atTop (𝓝 (f_lim ω)) := by
    filter_upwards [ae_tendsto_prefix_rnDeriv P Q,
      add_comm Q_inf P_inf ▸ ae_tendsto_prefix_rnDeriv Q P] with ω hp hq
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      ((hp.rpow_const (.inr hr0.le)).mul (hq.rpow_const (.inr h1r.le)))
  have hH_tendsto : Tendsto
      (fun N ↦ hellingerIntegral r (P_inf.map (res N)) (Q_inf.map (res N)))
      atTop (𝓝 (hellingerIntegral r P_inf Q_inf)) := by
    have h_int_lim := tendsto_lintegral_of_dominated_convergence' (fun _ ↦ (1 : ℝ≥0∞))
      hF_meas hF_bound (by simp) hF_tendsto
    have h_rhs : ∫⁻ ω, f_lim ω ∂M = hellingerIntegral r P_inf Q_inf :=
      lintegral_ofReal_rnDeriv_rpow_eq_hellingerIntegral P_inf Q_inf M
        (Measure.AbsolutelyContinuous.rfl.add_right' _) hr0 hr1
    have h_lhs : ∀ N, ∫⁻ ω, F N ω ∂M =
        hellingerIntegral r (P_inf.map (res N)) (Q_inf.map (res N)) := fun N ↦ by
      have hMN : M.map (res N) = P_inf.map (res N) + Q_inf.map (res N) :=
        Measure.map_add P_inf Q_inf (hres_meas N)
      have : IsFiniteMeasure (M.map (res N)) := isFiniteMeasure_map_of_measurable M (hres_meas N)
      have : IsProbabilityMeasure (P_inf.map (res N)) :=
        isProbabilityMeasure_map_of_measurable P_inf (hres_meas N)
      have : IsProbabilityMeasure (Q_inf.map (res N)) :=
        isProbabilityMeasure_map_of_measurable Q_inf (hres_meas N)
      rw [← lintegral_ofReal_rnDeriv_rpow_eq_hellingerIntegral
        (P_inf.map (res N)) (Q_inf.map (res N)) (M.map (res N))
        (by rw [hMN]; exact Measure.AbsolutelyContinuous.rfl.add_right' _) hr0 hr1,
        lintegral_map (by fun_prop) (hres_meas N)]
    simpa [h_lhs, h_rhs] using h_int_lim
  apply le_antisymm _ (tsum_renyiDiv_le_infinitePi P Q β)
  have hlog_tendsto := (EReal.continuous_toENNReal.tendsto _).comp
    ((continuous_neg.tendsto _).comp ((ENNReal.continuous_log.tendsto _).comp hH_tendsto))
  have h_lim_renyi : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, renyiDiv β (P n) (Q n))
      atTop (𝓝 (renyiDiv β P_inf Q_inf)) := by
    rw [renyiDiv_eq_of_lt_one P_inf Q_inf hβ0 hβ1]
    refine (ENNReal.Tendsto.const_mul hlog_tendsto (.inr ENNReal.ofReal_ne_top)).congr'
      (Eventually.of_forall fun N ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [← renyiDiv_eq_of_lt_one (P_inf.map (res N)) (Q_inf.map (res N)) hβ0 hβ1,
      renyiDiv_map_restrict_infinitePi P Q β N]
  exact (tendsto_nhds_unique h_lim_renyi
    (ENNReal.tendsto_nat_tsum fun n ↦ renyiDiv β (P n) (Q n))).le

/-- **Countable infinite product additivity of Rényi divergence**: for sequences of probability
measures `P, Q : ∀ n : ℕ, Measure (X n)` and finite positive order `0 < α < ∞`,
`renyiDiv α (Measure.infinitePi P) (Measure.infinitePi Q) = ∑' n, renyiDiv α (P n) (Q n)`. -/
theorem renyiDiv_infinitePi {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (P Q : ∀ n, Measure (X n)) [∀ n, IsProbabilityMeasure (P n)]
    [∀ n, IsProbabilityMeasure (Q n)] {α : ℝ≥0∞} (hα0 : 0 < α) (hαtop : α ≠ ∞) :
    renyiDiv α (Measure.infinitePi P) (Measure.infinitePi Q) = ∑' n, renyiDiv α (P n) (Q n) := by
  rcases lt_trichotomy α 1 with hlt1 | rfl | hgt1
  · exact renyiDiv_infinitePi_of_lt_one P Q hα0 hlt1
  · apply le_antisymm _ (tsum_renyiDiv_le_infinitePi P Q 1)
    refine le_of_tendsto tendsto_renyiDiv_nhdsLT_one ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ≥0∞) < 1)] with β ⟨hβ0, hβ1⟩
    rw [renyiDiv_infinitePi_of_lt_one P Q hβ0 hβ1]
    exact tsum_le_tsum fun n ↦ renyiDiv_mono hβ1.le
  · apply le_antisymm _ (tsum_renyiDiv_le_infinitePi P Q α)
    by_cases hsum_top : ∑' n, renyiDiv α (P n) (Q n) = ∞
    · rw [hsum_top]; exact le_top
    let P_inf := Measure.infinitePi P
    let Q_inf := Measure.infinitePi Q
    let M := P_inf + Q_inf
    let res (N : ℕ) := Finset.restrict (π := X) (Finset.range N)
    have hres_meas : ∀ N, Measurable (res N) := fun N ↦ Finset.measurable_restrict (Finset.range N)
    let S : ℝ≥0∞ := ∑' n, renyiDiv α (P n) (Q n)
    let r : ℝ := α.toReal
    have hr1 : 1 < r := by
      simpa [r] using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hαtop).2 hgt1
    let G : ℕ → (∀ n, X n) → ℝ≥0∞ := fun N ω ↦
      supercritRatio r ((((P_inf.map (res N)).rnDeriv (M.map (res N)) (res N ω)).toReal),
        (((Q_inf.map (res N)).rnDeriv (M.map (res N)) (res N ω)).toReal))
    have hG_meas : ∀ N, Measurable (G N) := fun N ↦ (measurable_supercritRatio r).comp (by fun_prop)
    have h_ae_lsc : ∀ᵐ ω ∂M,
        supercritRatio r ((P_inf.rnDeriv M ω).toReal, (Q_inf.rnDeriv M ω).toReal) ≤
          liminf (fun N ↦ G N ω) atTop := by
      filter_upwards [ae_tendsto_prefix_rnDeriv P Q,
        add_comm Q_inf P_inf ▸ ae_tendsto_prefix_rnDeriv Q P] with ω hp hq
      exact supercritRatio_le_liminf hr1 hp hq fun _ ↦ ENNReal.toReal_nonneg
    have hG_int : ∀ N, ∫⁻ ω, G N ω ∂M =
        hellingerIntegral r (P_inf.map (res N)) (Q_inf.map (res N)) := fun N ↦ by
      have : IsProbabilityMeasure (P_inf.map (res N)) :=
        isProbabilityMeasure_map_of_measurable P_inf (hres_meas N)
      have : IsProbabilityMeasure (Q_inf.map (res N)) :=
        isProbabilityMeasure_map_of_measurable Q_inf (hres_meas N)
      let ψ : (∀ i : Finset.range N, X i) → ℝ≥0∞ := fun y ↦
        supercritRatio r ((((P_inf.map (res N)).rnDeriv (M.map (res N)) y).toReal),
          (((Q_inf.map (res N)).rnDeriv (M.map (res N)) y).toReal))
      have hψ_meas : Measurable ψ := (measurable_supercritRatio r).comp (by fun_prop)
      calc
        ∫⁻ ω, G N ω ∂M = ∫⁻ y, ψ y ∂(M.map (res N)) := (lintegral_map hψ_meas (hres_meas N)).symm
        _ = hellingerIntegral r (P_inf.map (res N)) (Q_inf.map (res N)) := by
            dsimp only [ψ]
            rw [show M.map (res N) = P_inf.map (res N) + Q_inf.map (res N) from
              Measure.map_add P_inf Q_inf (hres_meas N)]
            exact lintegral_supercritRatio_eq_hellingerIntegral
              (P_inf.map (res N)) (Q_inf.map (res N)) hr1
    have hH_le : hellingerIntegral r P_inf Q_inf ≤
        EReal.exp (((r - 1 : ℝ) : EReal) * (S : EReal)) := by
      calc
        hellingerIntegral r P_inf Q_inf
          = ∫⁻ ω, supercritRatio r ((P_inf.rnDeriv M ω).toReal, (Q_inf.rnDeriv M ω).toReal) ∂M :=
            (lintegral_supercritRatio_eq_hellingerIntegral P_inf Q_inf hr1).symm
        _ ≤ ∫⁻ ω, liminf (fun N ↦ G N ω) atTop ∂M := lintegral_mono_ae h_ae_lsc
        _ ≤ liminf (fun N ↦ ∫⁻ ω, G N ω ∂M) atTop := lintegral_liminf_le hG_meas
        _ ≤ EReal.exp (((r - 1 : ℝ) : EReal) * (S : EReal)) :=
          liminf_le_of_frequently_le' ((Eventually.of_forall fun N ↦ by
            have : IsProbabilityMeasure (P_inf.map (res N)) :=
              isProbabilityMeasure_map_of_measurable P_inf (hres_meas N)
            have : IsProbabilityMeasure (Q_inf.map (res N)) :=
              isProbabilityMeasure_map_of_measurable Q_inf (hres_meas N)
            rw [hG_int N, ← exp_mul_renyiDiv hα0.ne' hgt1.ne' hαtop]
            refine EReal.exp_monotone (mul_le_mul_of_nonneg_left ?_
              (EReal.coe_nonneg.2 (sub_pos.2 hr1).le))
            rw [EReal.coe_ennreal_le_coe_ennreal_iff, renyiDiv_map_restrict_infinitePi P Q α N]
            exact sum_le_tsum (Finset.range N)).frequently)
    rw [renyiDiv_of_ne hα0.ne' hgt1.ne' hαtop]
    have hlog_le := ENNReal.log_monotone hH_le
    rw [EReal.log_exp] at hlog_le
    have hmul_le := mul_le_mul_of_nonneg_left hlog_le
      (EReal.coe_nonneg.2 (inv_nonneg.2 (sub_pos.2 hr1).le))
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ (sub_pos.2 hr1).ne',
      EReal.coe_one, one_mul] at hmul_le
    simpa using EReal.toENNReal_le_toENNReal hmul_le

end ProductAdditivity

/-! ### 5. Explicit Tsallis scalar integrand and Poisson Rényi divergence closed forms -/

section TsallisAndPoisson

/-- **Explicit scalar Tsallis integrand** `tsallisIntegrand α s t` on `[0, ∞]`, matching the
pointwise integrand of the generalized Tsallis divergence and the Rényi divergence of Poisson
distributions `poissonMeasure s` and `poissonMeasure t` across all orders `α : ℝ≥0` and rates
`s, t : ℝ≥0` under exact zero-division conventions. -/
def tsallisIntegrand (α s t : ℝ≥0) : ℝ≥0∞ :=
  if α = 0 then if s = 0 then (t : ℝ≥0∞) else 0
  else if α = 1 then
    if s = 0 then (t : ℝ≥0∞) else if t = 0 then ∞
    else ENNReal.ofReal ((s : ℝ) * Real.log ((s : ℝ) / (t : ℝ)) + (t : ℝ) - (s : ℝ))
  else if α < 1 then
    ENNReal.ofReal (((α : ℝ) * (s : ℝ) + (1 - (α : ℝ)) * (t : ℝ) -
      (s : ℝ) ^ (α : ℝ) * (t : ℝ) ^ (1 - (α : ℝ))) / (1 - (α : ℝ)))
  else
    if s = 0 then (t : ℝ≥0∞) else if t = 0 then ∞
    else ENNReal.ofReal (((α : ℝ) * (s : ℝ) + (1 - (α : ℝ)) * (t : ℝ) -
      (s : ℝ) ^ (α : ℝ) * (t : ℝ) ^ (1 - (α : ℝ))) / (1 - (α : ℝ)))

/-- Definitional unfolding of `tsallisIntegrand`. -/
theorem tsallisIntegrand_def (α s t : ℝ≥0) :
    tsallisIntegrand α s t =
      if α = 0 then if s = 0 then (t : ℝ≥0∞) else 0
      else if α = 1 then
        if s = 0 then (t : ℝ≥0∞) else if t = 0 then ∞
        else ENNReal.ofReal ((s : ℝ) * Real.log ((s : ℝ) / (t : ℝ)) + (t : ℝ) - (s : ℝ))
      else if α < 1 then
        ENNReal.ofReal (((α : ℝ) * (s : ℝ) + (1 - (α : ℝ)) * (t : ℝ) -
          (s : ℝ) ^ (α : ℝ) * (t : ℝ) ^ (1 - (α : ℝ))) / (1 - (α : ℝ)))
      else
        if s = 0 then (t : ℝ≥0∞) else if t = 0 then ∞
        else ENNReal.ofReal (((α : ℝ) * (s : ℝ) + (1 - (α : ℝ)) * (t : ℝ) -
          (s : ℝ) ^ (α : ℝ) * (t : ℝ) ^ (1 - (α : ℝ))) / (1 - (α : ℝ))) := by rfl

@[simp, grind =] theorem tsallisIntegrand_zero (s t : ℝ≥0) :
    tsallisIntegrand 0 s t = if s = 0 then (t : ℝ≥0∞) else 0 := by simp [tsallisIntegrand_def]

@[simp, grind =] theorem tsallisIntegrand_one (s t : ℝ≥0) :
    tsallisIntegrand 1 s t = if s = 0 then (t : ℝ≥0∞) else if t = 0 then ∞
      else ENNReal.ofReal ((s : ℝ) * Real.log ((s : ℝ) / (t : ℝ)) + (t : ℝ) - (s : ℝ)) := by
  simp [tsallisIntegrand_def]

@[simp, grind =] theorem tsallisIntegrand_of_lt_one {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (s t : ℝ≥0) : tsallisIntegrand α s t = ENNReal.ofReal
      (((α : ℝ) * (s : ℝ) + (1 - (α : ℝ)) * (t : ℝ) -
        (s : ℝ) ^ (α : ℝ) * (t : ℝ) ^ (1 - (α : ℝ))) / (1 - (α : ℝ))) := by
  rw [tsallisIntegrand_def, ite_eq_right hα0.ne', ite_eq_right hα1.ne, ite_eq_left hα1]

@[simp, grind =] theorem tsallisIntegrand_of_one_lt {α : ℝ≥0} (hα1 : 1 < α) (s t : ℝ≥0) :
    tsallisIntegrand α s t = if s = 0 then (t : ℝ≥0∞) else if t = 0 then ∞
      else ENNReal.ofReal (((α : ℝ) * (s : ℝ) + (1 - (α : ℝ)) * (t : ℝ) -
        (s : ℝ) ^ (α : ℝ) * (t : ℝ) ^ (1 - (α : ℝ))) / (1 - (α : ℝ))) := by
  rw [tsallisIntegrand_def, ite_eq_right (zero_lt_one.trans hα1).ne', ite_eq_right hα1.ne',
    ite_eq_right (not_lt.2 hα1.le)]

/-- Closed-form evaluation at `α = 1 / 2`:
`tsallisIntegrand (1 / 2) s t = ENNReal.ofReal ((Real.sqrt s - Real.sqrt t) ^ 2)`. -/
theorem tsallisIntegrand_half (s t : ℝ≥0) :
    tsallisIntegrand (1 / 2) s t =
      ENNReal.ofReal ((Real.sqrt (s : ℝ) - Real.sqrt (t : ℝ)) ^ 2) := by
  rw [tsallisIntegrand_of_lt_one (by norm_num) (by norm_num)]; congr 1
  rw [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  nlinarith [Real.sq_sqrt s.coe_nonneg, Real.sq_sqrt t.coe_nonneg]

/-- Self-vanishing of `tsallisIntegrand` across all orders and rates. -/
@[simp, grind =] theorem tsallisIntegrand_self (α s : ℝ≥0) : tsallisIntegrand α s s = 0 := by
  rcases eq_or_ne α 0 with rfl | hα0; · by_cases hs : s = 0 <;> simp [hs]
  rcases eq_or_ne α 1 with rfl | hα1; · by_cases hs : s = 0 <;> simp [hs]
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · rw [tsallisIntegrand_of_lt_one (pos_iff_ne_zero.2 hα0) hlt]
    rcases eq_or_ne s 0 with rfl | hs
    · simp [Real.zero_rpow (NNReal.coe_ne_zero.2 hα0)]
    · rw [← Real.rpow_add (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)), add_sub_cancel, Real.rpow_one,
        show ((α : ℝ) * (s : ℝ) + (1 - (α : ℝ)) * (s : ℝ) - (s : ℝ)) / (1 - (α : ℝ)) = 0 by ring,
        ENNReal.ofReal_zero]
  · rw [tsallisIntegrand_of_one_lt hgt]
    by_cases hs : s = 0; · simp [hs]
    rw [ite_eq_right hs, ite_eq_right hs,
      ← Real.rpow_add (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)), add_sub_cancel, Real.rpow_one,
      show ((α : ℝ) * (s : ℝ) + (1 - (α : ℝ)) * (s : ℝ) - (s : ℝ)) / (1 - (α : ℝ)) = 0 by ring,
      ENNReal.ofReal_zero]

/-- Nonnegativity of the subcritical real Tsallis expression (`α < 1`). -/
theorem tsallisReal_nonneg_of_lt_one {α : ℝ≥0} (hα1 : α < 1) (s t : ℝ≥0) :
    0 ≤ (((α : ℝ) * (s : ℝ) + (1 - (α : ℝ)) * (t : ℝ) -
      (s : ℝ) ^ (α : ℝ) * (t : ℝ) ^ (1 - (α : ℝ))) / (1 - (α : ℝ))) := by
  have hb : 0 < 1 - (α : ℝ) := sub_pos.2 (NNReal.coe_lt_coe.2 hα1)
  exact div_nonneg (sub_nonneg.2 (Real.geom_mean_le_arith_mean2_weighted α.coe_nonneg hb.le
    s.coe_nonneg t.coe_nonneg (add_sub_cancel (α : ℝ) 1))) hb.le

/-- Nonnegativity of the supercritical real Tsallis expression (`1 < α`, `0 < t`). -/
theorem tsallisReal_nonneg_of_one_lt {α : ℝ≥0} (hα1 : 1 < α) {s t : ℝ≥0} (ht : 0 < t) :
    0 ≤ (((α : ℝ) * (s : ℝ) + (1 - (α : ℝ)) * (t : ℝ) -
      (s : ℝ) ^ (α : ℝ) * (t : ℝ) ^ (1 - (α : ℝ))) / (1 - (α : ℝ))) := by
  have ha_gt1 : 1 < (α : ℝ) := NNReal.coe_lt_coe.2 hα1
  have ha_pos : 0 < (α : ℝ) := zero_lt_one.trans ha_gt1
  have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.2 ht
  have hgm := Real.geom_mean_le_arith_mean2_weighted (inv_nonneg.2 ha_pos.le)
    (sub_nonneg.2 (inv_le_one_of_one_le₀ ha_gt1.le))
    (mul_nonneg (Real.rpow_nonneg s.coe_nonneg (α : ℝ))
      (Real.rpow_nonneg t.coe_nonneg (1 - (α : ℝ))))
    t.coe_nonneg (add_sub_cancel (α : ℝ)⁻¹ 1)
  have hlhs : ((s : ℝ) ^ (α : ℝ) * (t : ℝ) ^ (1 - (α : ℝ))) ^ (α : ℝ)⁻¹ *
      (t : ℝ) ^ (1 - (α : ℝ)⁻¹) = (s : ℝ) := by
    rcases eq_or_ne s 0 with rfl | hs
    · simp [Real.zero_rpow ha_pos.ne', Real.zero_rpow (inv_pos.2 ha_pos).ne']
    · have hs_pos : 0 < (s : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
      rw [Real.mul_rpow (Real.rpow_nonneg hs_pos.le _) (Real.rpow_nonneg ht_pos.le _),
        ← Real.rpow_mul hs_pos.le, mul_inv_cancel₀ ha_pos.ne', Real.rpow_one,
        ← Real.rpow_mul ht_pos.le, mul_assoc, ← Real.rpow_add ht_pos,
        show (1 - (α : ℝ)) * (α : ℝ)⁻¹ + (1 - (α : ℝ)⁻¹) = 0 by field_simp [ha_pos.ne']; ring,
        Real.rpow_zero, mul_one]
  rw [hlhs] at hgm
  have hmul := mul_le_mul_of_nonneg_left hgm ha_pos.le
  have hrhs : (α : ℝ) * ((α : ℝ)⁻¹ * ((s : ℝ) ^ (α : ℝ) * (t : ℝ) ^ (1 - (α : ℝ))) +
      (1 - (α : ℝ)⁻¹) * (t : ℝ)) =
      (s : ℝ) ^ (α : ℝ) * (t : ℝ) ^ (1 - (α : ℝ)) + ((α : ℝ) - 1) * (t : ℝ) := by
    field_simp [ha_pos.ne']
  rw [hrhs] at hmul
  exact div_nonneg_of_nonpos (by linarith) (sub_nonpos.2 ha_gt1.le)

/-- Nonnegativity of the unit-order Kullback–Leibler real expression (`0 < s`, `0 < t`). -/
theorem tsallisKLReal_nonneg {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) :
    0 ≤ (s : ℝ) * Real.log ((s : ℝ) / (t : ℝ)) + (t : ℝ) - (s : ℝ) := by
  have hs_pos : 0 < (s : ℝ) := NNReal.coe_pos.2 hs
  have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.2 ht
  have hkl := klFun_nonneg (div_nonneg hs_pos.le ht_pos.le); rw [klFun_apply] at hkl
  have hmul := mul_nonneg ht_pos.le hkl
  have hid : (t : ℝ) * ((s : ℝ) / (t : ℝ) * Real.log ((s : ℝ) / (t : ℝ)) +
      1 - (s : ℝ) / (t : ℝ)) =
      (s : ℝ) * Real.log ((s : ℝ) / (t : ℝ)) + (t : ℝ) - (s : ℝ) := by field_simp [ht_pos.ne']
  linarith

/-- Joint measurability of `(s, t) ↦ tsallisIntegrand α s t` on `ℝ≥0 × ℝ≥0` for any `α : ℝ≥0`. -/
theorem measurable_tsallisIntegrand (α : ℝ≥0) :
    Measurable fun p : ℝ≥0 × ℝ≥0 ↦ tsallisIntegrand α p.1 p.2 := by
  have hs0 : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.1 = 0} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have ht0 : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.2 = 0} :=
    measurableSet_eq_fun measurable_snd measurable_const
  rcases eq_or_ne α 0 with rfl | hα0
  · simp only [tsallisIntegrand_zero]
    exact Measurable.ite hs0 measurable_snd.coe_nnreal_ennreal measurable_const
  rcases eq_or_ne α 1 with rfl | hα1
  · simp only [tsallisIntegrand_one]
    exact Measurable.ite hs0 measurable_snd.coe_nnreal_ennreal
      (Measurable.ite ht0 measurable_const (by fun_prop))
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · simp only [tsallisIntegrand_of_lt_one (pos_iff_ne_zero.2 hα0) hlt]; fun_prop
  · simp only [tsallisIntegrand_of_one_lt hgt]
    exact Measurable.ite hs0 measurable_snd.coe_nnreal_ennreal
      (Measurable.ite ht0 measurable_const (by fun_prop))

/-- Scalar homogeneity of `tsallisIntegrand` across all orders `α` and scaling factors `c ≥ 0`. -/
theorem tsallisIntegrand_mul (α c s t : ℝ≥0) :
    tsallisIntegrand α (c * s) (c * t) = (c : ℝ≥0∞) * tsallisIntegrand α s t := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [tsallisIntegrand_self]
  have hc_pos : 0 < (c : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  have hc_enn : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hc
  have hcs0 : c * s = 0 ↔ s = 0 := mul_eq_zero.trans (or_iff_right hc)
  have hct0 : c * t = 0 ↔ t = 0 := mul_eq_zero.trans (or_iff_right hc)
  have hrpow : ((c * s : ℝ≥0) : ℝ) ^ (α : ℝ) * ((c * t : ℝ≥0) : ℝ) ^ (1 - (α : ℝ)) =
      (c : ℝ) * ((s : ℝ) ^ (α : ℝ) * (t : ℝ) ^ (1 - (α : ℝ))) := by
    rw [NNReal.coe_mul, NNReal.coe_mul, Real.mul_rpow hc_pos.le s.coe_nonneg,
      Real.mul_rpow hc_pos.le t.coe_nonneg,
      show (c : ℝ) ^ (α : ℝ) * (s : ℝ) ^ (α : ℝ) *
          ((c : ℝ) ^ (1 - (α : ℝ)) * (t : ℝ) ^ (1 - (α : ℝ))) =
        ((c : ℝ) ^ (α : ℝ) * (c : ℝ) ^ (1 - (α : ℝ))) *
          ((s : ℝ) ^ (α : ℝ) * (t : ℝ) ^ (1 - (α : ℝ))) by ring,
      ← Real.rpow_add hc_pos, add_sub_cancel, Real.rpow_one]
  rcases eq_or_ne α 0 with rfl | hα0
  · simp only [tsallisIntegrand_zero, hcs0]; split_ifs <;> simp [ENNReal.coe_mul]
  rcases eq_or_ne α 1 with rfl | hα1
  · simp only [tsallisIntegrand_one, hcs0, hct0]
    split_ifs with hs ht
    · simp [ENNReal.coe_mul]
    · exact (ENNReal.mul_top hc_enn).symm
    · rw [NNReal.coe_mul, NNReal.coe_mul, mul_div_mul_left _ _ hc_pos.ne',
        show (c : ℝ) * (s : ℝ) * Real.log ((s : ℝ) / (t : ℝ)) + (c : ℝ) * (t : ℝ) -
            (c : ℝ) * (s : ℝ) =
          (c : ℝ) * ((s : ℝ) * Real.log ((s : ℝ) / (t : ℝ)) + (t : ℝ) - (s : ℝ)) by ring,
        ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_coe_nnreal]
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · rw [tsallisIntegrand_of_lt_one (pos_iff_ne_zero.2 hα0) hlt,
      tsallisIntegrand_of_lt_one (pos_iff_ne_zero.2 hα0) hlt, hrpow, NNReal.coe_mul, NNReal.coe_mul,
      show ((α : ℝ) * ((c : ℝ) * (s : ℝ)) + (1 - (α : ℝ)) * ((c : ℝ) * (t : ℝ)) -
          (c : ℝ) * ((s : ℝ) ^ (α : ℝ) * (t : ℝ) ^ (1 - (α : ℝ)))) / (1 - (α : ℝ)) =
        (c : ℝ) * (((α : ℝ) * (s : ℝ) + (1 - (α : ℝ)) * (t : ℝ) -
          (s : ℝ) ^ (α : ℝ) * (t : ℝ) ^ (1 - (α : ℝ))) / (1 - (α : ℝ))) by ring,
      ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_coe_nnreal]
  · simp only [tsallisIntegrand_of_one_lt hgt, hcs0, hct0]; split_ifs with hs ht
    · simp [ENNReal.coe_mul]
    · exact (ENNReal.mul_top hc_enn).symm
    · rw [hrpow, NNReal.coe_mul, NNReal.coe_mul,
        show ((α : ℝ) * ((c : ℝ) * (s : ℝ)) + (1 - (α : ℝ)) * ((c : ℝ) * (t : ℝ)) -
            (c : ℝ) * ((s : ℝ) ^ (α : ℝ) * (t : ℝ) ^ (1 - (α : ℝ)))) / (1 - (α : ℝ)) =
          (c : ℝ) * (((α : ℝ) * (s : ℝ) + (1 - (α : ℝ)) * (t : ℝ) -
            (s : ℝ) ^ (α : ℝ) * (t : ℝ) ^ (1 - (α : ℝ))) / (1 - (α : ℝ))) by ring,
        ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_coe_nnreal]

private lemma poissonMeasure_absolutelyContinuous_of_pos {t : ℝ≥0} (ht : 0 < t)
    (μ : Measure ℕ) : μ ≪ poissonMeasure t := by
  refine Measure.AbsolutelyContinuous.mk fun A _ hA ↦ ?_
  have hempty : A = ∅ := Set.eq_empty_of_forall_notMem fun n hn ↦
    (TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff t n).2 (.inl ht.ne')
      (measure_mono_null (Set.singleton_subset_iff.2 hn) hA)
  simp [hempty]

private lemma dirac_zero_absolutelyContinuous_poissonMeasure (t : ℝ≥0) :
    Measure.dirac 0 ≪ poissonMeasure t := by
  refine Measure.AbsolutelyContinuous.mk fun A hAm hA ↦ ?_
  by_cases h0 : (0 : ℕ) ∈ A
  · exact ((TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff t 0).2 (.inr rfl)
      (measure_mono_null (Set.singleton_subset_iff.2 h0) hA)).elim
  · simp [Measure.dirac_apply' 0 hAm, h0]

private lemma rnDeriv_dirac_zero_poissonMeasure_zero (t : ℝ≥0) :
    (Measure.dirac 0).rnDeriv (poissonMeasure t) 0 = ENNReal.ofReal (Real.exp (t : ℝ)) := by
  have h0_ne : poissonMeasure t {0} ≠ 0 :=
    (TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff t 0).2 (.inr rfl)
  rw [Measure.rnDeriv_eq_measure_singleton_div h0_ne (measure_ne_top _ _),
    Measure.dirac_apply_of_mem (mem_singleton 0), poissonMeasure_singleton]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _),
    one_div, ← Real.exp_neg, neg_neg]

private lemma ae_rnDeriv_dirac_zero_poissonMeasure_eq_zero (t : ℝ≥0) :
    ∀ᵐ n ∂poissonMeasure t, n ≠ 0 → (Measure.dirac 0).rnDeriv (poissonMeasure t) n = 0 := by
  have hcompl : (Measure.dirac 0 : Measure ℕ) ({0}ᶜ) = 0 := by simp
  filter_upwards [Measure.ae_rnDeriv_eq_zero_of_measure_eq_zero (ν := poissonMeasure t) hcompl]
    with n hn hn0 using hn hn0

private lemma renyiDiv_poissonMeasure_zero_left (α t : ℝ≥0) :
    renyiDiv (α : ℝ≥0∞) (poissonMeasure 0) (poissonMeasure t) = (t : ℝ≥0∞) := by
  rw [TauCeti.Probability.poissonMeasure_zero]
  rcases eq_or_ne α 0 with rfl | hα0
  · rw [ENNReal.coe_zero, renyiDiv_zero, hellingerIntegral_zero]
    have hset : {n : ℕ | 0 < (Measure.dirac 0).rnDeriv (poissonMeasure t) n} =ᵐ[poissonMeasure t]
        ({0} : Set ℕ) := by
      filter_upwards [ae_rnDeriv_dirac_zero_poissonMeasure_eq_zero t] with n hn
      by_cases hn0 : n = 0
      · subst hn0; simp [rnDeriv_dirac_zero_poissonMeasure_zero t, Real.exp_pos]
      · simp [hn0, hn hn0]
    rw [measure_congr hset, poissonMeasure_singleton]
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, EReal.coe_neg, neg_neg,
      EReal.real_coe_toENNReal, ENNReal.ofReal_coe_nnreal]
  rcases eq_or_ne α 1 with rfl | hα1
  · rw [ENNReal.coe_one, renyiDiv_one]
    have hac := dirac_zero_absolutelyContinuous_poissonMeasure t
    have hint : Integrable (llr (Measure.dirac 0) (poissonMeasure t)) (Measure.dirac 0) :=
      integrable_dirac (by simp)
    rw [klDiv_of_ac_of_integrable hac hint, integral_dirac, llr_def]; dsimp only
    rw [rnDeriv_dirac_zero_poissonMeasure_zero t, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      Real.log_exp]
    simp [ENNReal.ofReal_coe_nnreal]
  · have h0' : (α : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hα0
    have h1' : (α : ℝ≥0∞) ≠ 1 := ENNReal.coe_ne_one.2 hα1
    have hα_pos : 0 < (α : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hα0)
    rw [renyiDiv_of_ne h0' h1' ENNReal.coe_ne_top, ENNReal.coe_toReal,
      hellingerIntegral_of_pos_of_ac hα_pos (dirac_zero_absolutelyContinuous_poissonMeasure t)]
    have hae_ind : (fun n : ℕ ↦ (Measure.dirac 0).rnDeriv (poissonMeasure t) n ^ (α : ℝ))
        =ᵐ[poissonMeasure t]
        ({0} : Set ℕ).indicator (fun _ ↦ ENNReal.ofReal (Real.exp ((α : ℝ) * (t : ℝ)))) := by
      filter_upwards [ae_rnDeriv_dirac_zero_poissonMeasure_eq_zero t] with n hn
      by_cases hn0 : n = 0
      · subst hn0
        rw [indicator_of_mem (mem_singleton 0), rnDeriv_dirac_zero_poissonMeasure_zero t,
          ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm]
      · rw [indicator_of_notMem hn0, hn hn0, ENNReal.zero_rpow_of_pos hα_pos]
    rw [lintegral_congr_ae hae_ind, lintegral_indicator (measurableSet_singleton 0),
      setLIntegral_const, poissonMeasure_singleton]
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
      show (α : ℝ) * (t : ℝ) + -(t : ℝ) = ((α : ℝ) - 1) * (t : ℝ) by ring,
      ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_mul,
      inv_mul_cancel_left₀ (sub_ne_zero.2 (NNReal.coe_ne_one.2 hα1)),
      EReal.real_coe_toENNReal, ENNReal.ofReal_coe_nnreal]

/-- **Rényi divergence of Poisson distributions**: for every finite order `α : ℝ≥0` and rates
`s, t : ℝ≥0`, `renyiDiv α (poissonMeasure s) (poissonMeasure t) = tsallisIntegrand α s t`. -/
theorem renyiDiv_poissonMeasure (α s t : ℝ≥0) :
    renyiDiv (α : ℝ≥0∞) (poissonMeasure s) (poissonMeasure t) = tsallisIntegrand α s t := by
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [renyiDiv_poissonMeasure_zero_left]
    rcases eq_or_ne α 0 with rfl | hα0; · simp
    rcases eq_or_ne α 1 with rfl | hα1; · simp
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · rw [tsallisIntegrand_of_lt_one (pos_iff_ne_zero.2 hα0) hlt]
      have h1α : (1 : ℝ) - (α : ℝ) ≠ 0 := (sub_pos.2 (NNReal.coe_lt_coe.2 hlt)).ne'
      simp [Real.zero_rpow (NNReal.coe_ne_zero.2 hα0), mul_div_cancel_left₀ _ h1α,
        ENNReal.ofReal_coe_nnreal]
    · simp [tsallisIntegrand_of_one_lt hgt]
  have hs_pos : 0 < s := pos_iff_ne_zero.2 hs0
  rcases eq_or_ne α 0 with rfl | hα0
  · rw [ENNReal.coe_zero, tsallisIntegrand_zero, ite_eq_right hs0]
    exact renyiDiv_zero_eq_zero_iff.2 (poissonMeasure_absolutelyContinuous_of_pos hs_pos _)
  have hα_pos : 0 < α := pos_iff_ne_zero.2 hα0
  have hα_rpos : 0 < (α : ℝ) := NNReal.coe_pos.2 hα_pos
  rcases eq_or_ne t 0 with rfl | ht0
  · have hnot_ac : ¬ poissonMeasure s ≪ poissonMeasure 0 := by
      rw [TauCeti.Probability.poissonMeasure_zero]
      exact fun hac ↦ (TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff s 1).2 (.inl hs0)
        (hac (by simp))
    rcases eq_or_ne α 1 with rfl | hα1
    · rw [ENNReal.coe_one, renyiDiv_one, klDiv_of_not_ac hnot_ac, tsallisIntegrand_one,
        ite_eq_right hs0, ite_eq_left rfl]
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · have hlt_r : (α : ℝ) < 1 := NNReal.coe_lt_coe.2 hlt
      have h1α_pos : 0 < 1 - (α : ℝ) := sub_pos.2 hlt_r
      have hcoe_eq : ENNReal.ofReal (α : ℝ) = (α : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      have hcoe_sub : ENNReal.ofReal (1 - (α : ℝ)) = ((1 - α : ℝ≥0) : ℝ≥0∞) := by
        rw [← NNReal.coe_one, ← NNReal.coe_sub hlt.le, ENNReal.ofReal_coe_nnreal]
      have hskew := mul_renyiDiv_one_sub (μ := poissonMeasure s) (ν := poissonMeasure 0)
        hα_rpos hlt_r
      rw [hcoe_eq, hcoe_sub, renyiDiv_poissonMeasure_zero_left (1 - α) s, ← hcoe_sub,
        ← hcoe_eq] at hskew
      have hrhs : ENNReal.ofReal (1 - (α : ℝ))⁻¹ *
          (ENNReal.ofReal (α : ℝ) * (s : ℝ≥0∞)) = tsallisIntegrand α s 0 := by
        rw [tsallisIntegrand_of_lt_one hα_pos hlt, NNReal.coe_zero,
          Real.zero_rpow h1α_pos.ne', ← ENNReal.ofReal_coe_nnreal (p := s),
          ← ENNReal.ofReal_mul hα_rpos.le, ← ENNReal.ofReal_mul (inv_nonneg.2 h1α_pos.le)]
        congr 1; ring
      rw [← hcoe_eq, ← hrhs, ← hskew, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 h1α_pos.le),
        inv_mul_cancel₀ h1α_pos.ne', ENNReal.ofReal_one, one_mul]
    · have hgt_r : (1 : ℝ) < (α : ℝ) := NNReal.coe_lt_coe.2 hgt
      rw [renyiDiv_of_ne (ENNReal.coe_ne_zero.2 hα0) (ENNReal.coe_ne_one.2 hα1)
        ENNReal.coe_ne_top, ENNReal.coe_toReal,
        hellingerIntegral_of_one_lt_of_not_ac hgt_r hnot_ac,
        ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.2 (sub_pos.2 hgt_r)),
        EReal.toENNReal_top, tsallisIntegrand_of_one_lt hgt, ite_eq_right hs0, ite_eq_left rfl]
  · have ht_pos : 0 < t := pos_iff_ne_zero.2 ht0
    have hs_rpos : 0 < (s : ℝ) := NNReal.coe_pos.2 hs_pos
    have ht_rpos : 0 < (t : ℝ) := NNReal.coe_pos.2 ht_pos
    have hac : poissonMeasure s ≪ poissonMeasure t :=
      poissonMeasure_absolutelyContinuous_of_pos ht_pos _
    have hrn_pt : ∀ n : ℕ, (poissonMeasure s).rnDeriv (poissonMeasure t) n =
        ENNReal.ofReal (Real.exp ((t : ℝ) - (s : ℝ)) * ((s : ℝ) / (t : ℝ)) ^ n) := fun n ↦ by
      have ht_ne : poissonMeasure t {n} ≠ 0 :=
        (TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff t n).2 (.inl ht0)
      rw [Measure.rnDeriv_eq_measure_singleton_div ht_ne (measure_ne_top _ _),
        poissonMeasure_singleton, poissonMeasure_singleton,
        ← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1
      have hfac : (n ! : ℝ) ≠ 0 := by positivity
      have htn : (t : ℝ) ^ n ≠ 0 := pow_ne_zero n ht_rpos.ne'
      rw [div_pow, Real.exp_sub]
      field_simp [hfac, htn, (Real.exp_pos (-(t : ℝ))).ne', (Real.exp_pos (s : ℝ)).ne',
        (Real.exp_pos (t : ℝ)).ne']
      simp_rw [← Real.exp_add, neg_add_cancel]
    rcases eq_or_ne α 1 with rfl | hα1
    · rw [ENNReal.coe_one, renyiDiv_one, tsallisIntegrand_one, ite_eq_right hs0, ite_eq_right ht0]
      have hllr_eq : llr (poissonMeasure s) (poissonMeasure t) =
          fun n : ℕ ↦ ((t : ℝ) - (s : ℝ)) + (n : ℝ) * Real.log ((s : ℝ) / (t : ℝ)) := by
        ext n
        have hpos_pow : 0 < ((s : ℝ) / (t : ℝ)) ^ n := pow_pos (div_pos hs_rpos ht_rpos) n
        rw [llr_def]; dsimp only
        rw [hrn_pt n, ENNReal.toReal_ofReal (by positivity),
          Real.log_mul (Real.exp_pos _).ne' hpos_pow.ne', Real.log_exp, Real.log_pow]
      have hint_n : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure s) := by
        simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure s zero_le_one
      have hint_llr :
          Integrable (llr (poissonMeasure s) (poissonMeasure t)) (poissonMeasure s) := by
        rw [hllr_eq]; exact (integrable_const _).add (hint_n.mul_const _)
      rw [klDiv_of_ac_of_integrable hac hint_llr, hllr_eq,
        integral_add (integrable_const _) (hint_n.mul_const _), integral_const,
        integral_mul_const, TauCeti.Probability.integral_natCast_poissonMeasure]
      simp only [probReal_univ, smul_eq_mul, one_mul]
      congr 1; ring
    · rw [renyiDiv_of_ne (ENNReal.coe_ne_zero.2 hα0) (ENNReal.coe_ne_one.2 hα1)
        ENNReal.coe_ne_top, ENNReal.coe_toReal, hellingerIntegral_of_pos_of_ac hα_rpos hac]
      let z : ℝ := ((s : ℝ) / (t : ℝ)) ^ (α : ℝ)
      have hrpow_pt : ∀ n : ℕ, ((poissonMeasure s).rnDeriv (poissonMeasure t) n) ^ (α : ℝ) =
          ENNReal.ofReal (Real.exp ((α : ℝ) * ((t : ℝ) - (s : ℝ))) * z ^ n) := fun n ↦ by
        rw [hrn_pt n, ENNReal.ofReal_rpow_of_pos (by positivity),
          Real.mul_rpow (Real.exp_nonneg _) (pow_nonneg (div_nonneg hs_rpos.le ht_rpos.le) n),
          ← Real.exp_mul, mul_comm ((t : ℝ) - (s : ℝ)),
          ← Real.rpow_natCast ((s : ℝ) / (t : ℝ)),
          ← Real.rpow_mul (div_nonneg hs_rpos.le ht_rpos.le),
          mul_comm (n : ℝ), Real.rpow_mul (div_nonneg hs_rpos.le ht_rpos.le), Real.rpow_natCast]
      simp_rw [hrpow_pt]
      have hsum_raw := (TauCeti.Probability.hasSum_pow_poissonMeasure t z).mul_left
        (Real.exp ((α : ℝ) * ((t : ℝ) - (s : ℝ))))
      have hsum : HasSum (fun k : ℕ ↦ Real.exp (-(t : ℝ)) * (t : ℝ) ^ k / k ! *
          (Real.exp ((α : ℝ) * ((t : ℝ) - (s : ℝ))) * z ^ k))
          (Real.exp (-((α : ℝ) * (s : ℝ) + (1 - (α : ℝ)) * (t : ℝ) -
            (s : ℝ) ^ (α : ℝ) * (t : ℝ) ^ (1 - (α : ℝ))))) := by
        convert hsum_raw using 1
        · ext k; ring
        · rw [← Real.exp_add]; congr 1
          have hzt : z * (t : ℝ) = (s : ℝ) ^ (α : ℝ) * (t : ℝ) ^ (1 - (α : ℝ)) := by
            dsimp [z]
            rw [Real.div_rpow hs_rpos.le ht_rpos.le, div_mul_eq_mul_div, mul_div_assoc]
            congr 1
            rw [div_eq_iff (Real.rpow_pos_of_pos ht_rpos _).ne', ← Real.rpow_add ht_rpos,
              sub_add_cancel, Real.rpow_one]
          linarith
      rw [TauCeti.Probability.lintegral_ofReal_poissonMeasure (fun _ ↦ by positivity) t hsum,
        ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_mul,
        EReal.real_coe_toENNReal]
      have hcoef : ((α : ℝ) - 1)⁻¹ *
          (-((α : ℝ) * (s : ℝ) + (1 - (α : ℝ)) * (t : ℝ) -
            (s : ℝ) ^ (α : ℝ) * (t : ℝ) ^ (1 - (α : ℝ)))) =
          (((α : ℝ) * (s : ℝ) + (1 - (α : ℝ)) * (t : ℝ) -
            (s : ℝ) ^ (α : ℝ) * (t : ℝ) ^ (1 - (α : ℝ))) / (1 - (α : ℝ))) := by
        have hne : (1 : ℝ) - (α : ℝ) ≠ 0 := sub_ne_zero.2 (NNReal.coe_ne_one.2 hα1).symm
        have hne' : (α : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (NNReal.coe_ne_one.2 hα1)
        field_simp [hne, hne']; ring
      rw [hcoef]
      rcases lt_or_gt_of_ne hα1 with hlt | hgt
      · rw [tsallisIntegrand_of_lt_one hα_pos hlt]
      · rw [tsallisIntegrand_of_one_lt hgt, ite_eq_right hs0, ite_eq_right ht0]

/-- Scalar homogeneity of Poisson Rényi divergence across all orders `α : ℝ≥0` and scaling
factors `c : ℝ≥0`. -/
theorem renyiDiv_poissonMeasure_mul (α c s t : ℝ≥0) :
    renyiDiv (α : ℝ≥0∞) (poissonMeasure (c * s)) (poissonMeasure (c * t)) =
      (c : ℝ≥0∞) * renyiDiv (α : ℝ≥0∞) (poissonMeasure s) (poissonMeasure t) := by
  rw [renyiDiv_poissonMeasure, renyiDiv_poissonMeasure, tsallisIntegrand_mul]

end TsallisAndPoisson

end Papers.arxiv_2404_00294

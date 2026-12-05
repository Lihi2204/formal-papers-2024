module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamedou Ould-Haye, Anne Philippe,
   "Asymptotics for irregularly observed long memory processes", arXiv:2409.09498v1,
   https://arxiv.org/abs/2409.09498v1, DOI: https://doi.org/10.1016/j.spa.2025.104631. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SkorokhodSpace.UnitInterval
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2409_09498.RenewalQuantiles
public import Papers.arxiv_2409_09498.StableSubordinator
public import TauCeti.Probability.Distributions.Pareto.Basic

import PaperLib.Analysis.Asymptotics.Tauberian.Abelian
import PaperLib.Probability.Renewal.IntegratedTail.Laplace
import PaperLib.Probability.SkorokhodSpace.Cylindrical
import PaperLib.Probability.SkorokhodSpace.MonotoneWalkTightness
import PaperLib.Probability.SkorokhodSpace.Tightness
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Papers.arxiv_2409_09498.RenewalMoments
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Laplace Continuity and Stable Attraction (`0 < α < 1`)

Establishes Laplace-transform continuity on `[0, ∞)`, Abelian Laplace asymptotics,
one-dimensional, finite-dimensional, and full Skorokhod $\mathcal{D}[0, 1]$ functional stable
attraction for `0 < α < 1`, and the Pareto(`1/2`) constant counterexample witness from Section 2
and the Appendix of Ould-Haye and Philippe (`arXiv:2409.09498`).

## Main declarations

- `Papers.«arxiv-2409.09498».tendstoInDistribution_of_tendsto_laplaceTransform`,
  `HasHeavyTail.tendsto_one_sub_laplace_div_rpow_alpha`,
  `tendstoInDistribution_renewalWalk_div_gamma_seq`,
  `tendstoInDistribution_renewalWalk_div_gamma`,
  `tendstoInDistribution_renewalWalk_div_unit`,
  `tendstoInDistribution_renewalWalk_fidi`,
  `IsUnitAlphaStableSubordinator.pathD01`,
  `IsUnitAlphaStableSubordinator.measurable_pathD01`,
  `tendstoInDistribution_flatRightInterpD01_renewalWalk`,
  `not_tendstoInDistribution_pareto_half_unit_laplace`.

## Source correspondence

In `subsampling.tex`:
- `\label{parti}`, `\label{fclt}`:
  `tendstoInDistribution_renewalWalk_div_gamma`, `tendstoInDistribution_renewalWalk_fidi`,
  `tendstoInDistribution_flatRightInterpD01_renewalWalk`.

## Formalization notes

- For `b_n` with `1 / (1 - F(b_n)) = n`, `T_n / b_n →^d Γ(1 - α)^{1/α} L₁` (Laplace transform
  `exp(-Γ(1 - α) λ^α)`), not the unit-Laplace stable variable `L₁` (`exp(-λ^α)`); see
  `not_tendstoInDistribution_pareto_half_unit_laplace`.
-/

@[expose] public section

noncomputable section

open Asymptotics BoundedContinuousFunction Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2409_09498

/-! ### Laplace Continuity, Abelian Asymptotics, and Stable Attraction (`0 < α < 1`) -/

section LaplaceAndLimitLaws

private lemma ext_of_laplace_nonneg' {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Set.Iio 0) = 0) (hν : ν (Set.Iio 0) = 0)
    (h : ∀ lam : ℝ, 0 ≤ lam →
      ∫ x, Real.exp (-lam * x) ∂μ = ∫ x, Real.exp (-lam * x) ∂ν) : μ = ν := by
  have hμ_ae : ∀ᵐ x ∂μ, 0 ≤ x := ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_le.mp hx) hμ)
  have hν_ae : ∀ᵐ x ∂ν, 0 ≤ x := ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_le.mp hx) hν)
  have hmap : μ.map Real.toNNReal = ν.map Real.toNNReal := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun t ht ↦ ?_
    have hc : Continuous fun x : ℝ≥0 ↦ Real.exp (-t * (x : ℝ)) := by fun_prop
    rw [integral_map continuous_real_toNNReal.measurable.aemeasurable hc.aestronglyMeasurable,
      integral_map continuous_real_toNNReal.measurable.aemeasurable hc.aestronglyMeasurable,
      integral_congr_ae (hμ_ae.mono fun x hx ↦ congrArg Real.exp (by rw [Real.coe_toNNReal x hx])),
      integral_congr_ae (hν_ae.mono fun x hx ↦ congrArg Real.exp (by rw [Real.coe_toNNReal x hx]))]
    exact h t ht
  have hback (ρ : Measure ℝ) (hρ : ∀ᵐ x ∂ρ, 0 ≤ x) :
      (ρ.map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) = ρ := by
    rw [Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable,
      Measure.map_congr (hρ.mono fun x hx ↦ Real.coe_toNNReal x hx :
        (NNReal.toReal ∘ Real.toNNReal) =ᵐ[ρ] id), Measure.map_id]
  rw [← hback μ hμ_ae, hmap, hback ν hν_ae]

/-- Continuity of the Laplace transform on `[0, ∞)` for nonnegative random variables:
pointwise convergence of `E[exp(-lam * X_n)] → E[exp(-lam * Z)]` for all `lam ≥ 0` implies
`TendstoInDistribution X atTop Z P P'`. -/
theorem tendstoInDistribution_of_tendsto_laplaceTransform
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    [IsProbabilityMeasure P'] {X : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ}
    (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
    (hX_nn : ∀ n, 0 ≤ᵐ[P n] X n) (hZ_nn : 0 ≤ᵐ[P'] Z)
    (hlap : ∀ lam ≥ 0, Tendsto (fun n ↦ ∫ ω, Real.exp (-lam * X n ω) ∂P n) atTop
      (𝓝 (∫ ω', Real.exp (-lam * Z ω') ∂P'))) :
    TendstoInDistribution X atTop Z P P' := by
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨(P n).map (X n), inferInstance⟩
  let μ : ProbabilityMeasure ℝ := ⟨P'.map Z, inferInstance⟩
  have hμs_nn (n : ℕ) : (μs n : Measure ℝ) (Set.Iio 0) = 0 := by
    change ((P n).map (X n)) (Set.Iio 0) = 0
    rw [Measure.map_apply (hX n) measurableSet_Iio, measure_eq_zero_iff_ae_notMem]
    exact (hX_nn n).mono fun _ (hω : 0 ≤ X n _) ↦ not_lt.mpr hω
  have hμ_nn : (μ : Measure ℝ) (Set.Iio 0) = 0 := by
    change (P'.map Z) (Set.Iio 0) = 0
    rw [Measure.map_apply hZ measurableSet_Iio, measure_eq_zero_iff_ae_notMem]
    exact hZ_nn.mono fun _ (hω : 0 ≤ Z _) ↦ not_lt.mpr hω
  have hμ_ae : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x :=
    ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_le.mp hx) hμ_nn)
  have hμs_ae (n : ℕ) : ∀ᵐ x ∂(μs n : Measure ℝ), 0 ≤ x :=
    ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_le.mp hx) (hμs_nn n))
  have hmap_lap (n : ℕ) (lam : ℝ) :
      ∫ x, Real.exp (-lam * x) ∂(μs n : Measure ℝ) = ∫ ω, Real.exp (-lam * X n ω) ∂P n :=
    integral_map (hX n).aemeasurable (by fun_prop)
  have hmap_Z (lam : ℝ) :
      ∫ x, Real.exp (-lam * x) ∂(μ : Measure ℝ) = ∫ ω', Real.exp (-lam * Z ω') ∂P' :=
    integral_map hZ.aemeasurable (by fun_prop)
  have htight :
      IsTightMeasureSet {((ν : ProbabilityMeasure ℝ) : Measure ℝ) | ν ∈ Set.range μs} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ⟨Set.Icc (-1 : ℝ) 1, isCompact_Icc, fun _ _ ↦ le_top⟩
    let δ : ℝ := min (1 / 2 : ℝ) (ε.toReal / 8)
    have hδ : 0 < δ := lt_min (by norm_num) (by positivity [ENNReal.toReal_pos hε.ne' hε_top])
    have h_lam0 : Tendsto (fun lam : ℝ ↦ ∫ x, Real.exp (-lam * x) ∂(μ : Measure ℝ))
        (𝓝[>] 0) (𝓝 1) := by
      have hdom : Tendsto (fun lam : ℝ ↦ ∫ x, Real.exp (-lam * x) ∂(μ : Measure ℝ))
          (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : ℝ, (1 : ℝ) ∂(μ : Measure ℝ))) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (Eventually.of_forall fun lam ↦
            (by fun_prop : Measurable fun x : ℝ ↦ Real.exp (-lam * x)).aestronglyMeasurable)
          ?_ (integrable_const 1) ?_
        · filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
          filter_upwards [hμ_ae] with x hx
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) hx
        · filter_upwards [hμ_ae] with x _
          simpa using ((continuous_neg.mul continuous_const).rexp.tendsto (0 : ℝ)).mono_left
            nhdsWithin_le_nhds
      simpa using hdom
    obtain ⟨lam₀, hlam₀_pos, hlam₀_near⟩ :
        ∃ lam₀ > (0 : ℝ), 1 - ∫ x, Real.exp (-lam₀ * x) ∂(μ : Measure ℝ) < δ := by
      have hev := (h_lam0.eventually (Metric.ball_mem_nhds (1 : ℝ) hδ)).and self_mem_nhdsWithin
      obtain ⟨lam₀, hdist_mem, hpos⟩ := hev.exists
      have hdist : dist (∫ x, Real.exp (-lam₀ * x) ∂(μ : Measure ℝ)) 1 < δ := hdist_mem
      rw [Real.dist_eq, abs_lt] at hdist
      exact ⟨lam₀, hpos, by linarith [hdist.1]⟩
    have hlap_lim : Tendsto (fun n ↦ ∫ x, Real.exp (-lam₀ * x) ∂(μs n : Measure ℝ)) atTop
        (𝓝 (∫ x, Real.exp (-lam₀ * x) ∂(μ : Measure ℝ))) := by
      simpa only [hmap_lap, hmap_Z] using hlap lam₀ hlam₀_pos.le
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlap_lim.eventually (Metric.ball_mem_nhds _ hδ))
    let R₁ : ℝ := lam₀⁻¹
    have hR₁_pos : 0 < R₁ := inv_pos.mpr hlam₀_pos
    have h_tail_ge (n : ℕ) (hn : N ≤ n) : (μs n : Measure ℝ) (Set.Icc (-R₁) R₁)ᶜ ≤ ε := by
      have hdist : dist (∫ x, Real.exp (-lam₀ * x) ∂(μs n : Measure ℝ))
          (∫ x, Real.exp (-lam₀ * x) ∂(μ : Measure ℝ)) < δ := hN n hn
      rw [Real.dist_eq, abs_lt] at hdist
      have h1_sub : 1 - ∫ x, Real.exp (-lam₀ * x) ∂(μs n : Measure ℝ) < 2 * δ := by
        linarith [hdist.1, hlam₀_near]
      let g : ℝ → ℝ := fun x ↦ 1 - Real.exp (-lam₀ * x)
      have hexp_int : Integrable (fun x : ℝ ↦ Real.exp (-lam₀ * x)) (μs n : Measure ℝ) :=
        (integrable_const (1 : ℝ)).mono'
          (by fun_prop : Measurable fun x : ℝ ↦ Real.exp (-lam₀ * x)).aestronglyMeasurable
          ((hμs_ae n).mono fun x hx ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
            exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam₀_pos.le) hx)
      have hg_int : Integrable g (μs n : Measure ℝ) := (integrable_const 1).sub hexp_int
      have hg_nn : 0 ≤ᵐ[(μs n : Measure ℝ)] g := (hμs_ae n).mono fun x hx ↦ by
        change 0 ≤ 1 - Real.exp (-lam₀ * x)
        rw [sub_nonneg, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam₀_pos.le) hx
      have hmarkov := mul_meas_ge_le_integral_of_nonneg hg_nn hg_int (1 - Real.exp (-1))
      have hc_pos : 0 < 1 - Real.exp (-1) := by
        linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
      have hc_half : (1 / 2 : ℝ) ≤ 1 - Real.exp (-1) := by
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hinv : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ zero_lt_two he2
        linarith
      have hsub : (Set.Icc (-R₁) R₁)ᶜ ∩ {x : ℝ | 0 ≤ x} ⊆
          {x : ℝ | 1 - Real.exp (-1) ≤ g x} := by
        rintro x ⟨hx_out, hx_nn⟩
        change x ∉ Set.Icc (-R₁) R₁ at hx_out; change 0 ≤ x at hx_nn
        have hRx : R₁ < x := by
          by_contra hle; push Not at hle; exact hx_out ⟨by linarith, hle⟩
        change 1 - Real.exp (-1) ≤ 1 - Real.exp (-lam₀ * x)
        have hexp_le : Real.exp (-lam₀ * x) ≤ Real.exp (-1) := by
          rw [Real.exp_le_exp]
          calc -lam₀ * x ≤ -lam₀ * R₁ := by nlinarith
            _ = -1 := by dsimp only [R₁]; field_simp [hlam₀_pos.ne']
        linarith
      have hmeas_compl : (μs n : Measure ℝ).real (Set.Icc (-R₁) R₁)ᶜ ≤
          (μs n : Measure ℝ).real {x : ℝ | 1 - Real.exp (-1) ≤ g x} := by
        have hcov : (Set.Icc (-R₁) R₁)ᶜ ⊆
            ((Set.Icc (-R₁) R₁)ᶜ ∩ {x : ℝ | 0 ≤ x}) ∪ Set.Iio 0 := fun x hx ↦ by
          rcases le_or_gt 0 x with h0 | hlt
          · exact Or.inl ⟨hx, h0⟩
          · exact Or.inr hlt
        have hnull : (μs n : Measure ℝ).real (Set.Iio 0) = 0 := by
          rw [measureReal_def, hμs_nn n, ENNReal.toReal_zero]
        calc (μs n : Measure ℝ).real (Set.Icc (-R₁) R₁)ᶜ
            ≤ (μs n : Measure ℝ).real ((Set.Icc (-R₁) R₁)ᶜ ∩ {x : ℝ | 0 ≤ x}) +
                (μs n : Measure ℝ).real (Set.Iio 0) :=
              (measureReal_mono hcov).trans (measureReal_union_le _ _)
          _ = (μs n : Measure ℝ).real ((Set.Icc (-R₁) R₁)ᶜ ∩ {x : ℝ | 0 ≤ x}) := by
              rw [hnull, add_zero]
          _ ≤ (μs n : Measure ℝ).real {x : ℝ | 1 - Real.exp (-1) ≤ g x} := measureReal_mono hsub
      have hint_g :
          ∫ x, g x ∂(μs n : Measure ℝ) = 1 - ∫ x, Real.exp (-lam₀ * x) ∂(μs n : Measure ℝ) := by
        dsimp only [g]; rw [integral_sub (integrable_const 1) hexp_int, integral_const,
          probReal_univ, smul_eq_mul, one_mul]
      have hle_real : (μs n : Measure ℝ).real (Set.Icc (-R₁) R₁)ᶜ ≤ ε.toReal := by
        have h1 : (1 - Real.exp (-1)) * (μs n : Measure ℝ).real (Set.Icc (-R₁) R₁)ᶜ ≤ 2 * δ :=
          (mul_le_mul_of_nonneg_left hmeas_compl hc_pos.le).trans
            (hmarkov.trans (hint_g ▸ h1_sub.le))
        have h2 : (1 / 2 : ℝ) * (μs n : Measure ℝ).real (Set.Icc (-R₁) R₁)ᶜ ≤
            2 * (ε.toReal / 8) :=
          (mul_le_mul_of_nonneg_right hc_half measureReal_nonneg).trans
            (h1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two))
        linarith [ENNReal.toReal_nonneg (a := ε)]
      rw [← ENNReal.ofReal_toReal (measure_ne_top (μs n : Measure ℝ) _),
        ← ENNReal.ofReal_toReal hε_top]
      exact ENNReal.ofReal_le_ofReal hle_real
    have hfin_box : ∀ n : ℕ, ∃ R ≥ (0 : ℝ), (μs n : Measure ℝ) (Set.Icc (-R) R)ᶜ ≤ ε := by
      intro n
      obtain ⟨K, hKc, hKε⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (isTightMeasureSet_singleton (μ := (μs n : Measure ℝ))) ε hε
      have hKε' : (μs n : Measure ℝ) Kᶜ ≤ ε := hKε (μs n : Measure ℝ) rfl
      rcases K.eq_empty_or_nonempty with rfl | hK_ne
      · refine ⟨0, le_rfl, (measure_mono (Set.subset_univ _)).trans ?_⟩
        simpa using hKε'
      obtain ⟨b, hb⟩ := hKc.bddAbove; obtain ⟨a, ha⟩ := hKc.bddBelow
      let R : ℝ := max 0 (max (-a) b)
      have hK_sub : K ⊆ Set.Icc (-R) R := fun x hx ↦
        ⟨by linarith [ha hx, le_max_left (-a) b, le_max_right 0 (max (-a) b)],
          (hb hx).trans ((le_max_right (-a) b).trans (le_max_right 0 (max (-a) b)))⟩
      exact ⟨R, le_max_left _ _, (measure_mono (Set.compl_subset_compl.mpr hK_sub)).trans hKε'⟩
    choose R_fn hR_nn hR_bd using hfin_box
    let R_max : ℝ := (Finset.Icc 0 N).sup' ⟨0, by simp⟩ R_fn
    let R : ℝ := max R₁ R_max
    refine ⟨Set.Icc (-R) R, isCompact_Icc, ?_⟩
    rintro _ ⟨ν, ⟨n, rfl⟩, rfl⟩
    by_cases hn : N ≤ n
    · refine (measure_mono (Set.compl_subset_compl.mpr (Set.Icc_subset_Icc ?_ ?_))).trans
        (h_tail_ge n hn)
      · linarith [le_max_left R₁ R_max]
      · exact le_max_left R₁ R_max
    · push Not at hn
      have hRn : R_fn n ≤ R :=
        (Finset.le_sup' R_fn (Finset.mem_Icc.mpr ⟨Nat.zero_le n, hn.le⟩)).trans
          (le_max_right R₁ R_max)
      exact (measure_mono (Set.compl_subset_compl.mpr (Set.Icc_subset_Icc (by linarith) hRn))).trans
        (hR_bd n)
  have hcompact : IsCompact (closure (Set.range μs)) :=
    isCompact_closure_of_isTightMeasureSet htight
  refine ⟨fun n ↦ (hX n).aemeasurable, hZ.aemeasurable, ?_⟩
  change Tendsto μs atTop (𝓝 μ)
  refine hcompact.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n ↦ subset_closure ⟨n, rfl⟩) fun ν _ hcluster ↦ ?_
  obtain ⟨U, hU, hU_tend⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  have hν_nn : (ν : Measure ℝ) (Set.Iio 0) = 0 := by
    have hstep (m : ℕ) (hm : 1 ≤ m) : (ν : Measure ℝ) (Set.Iic (-(1 / (m : ℝ)))) = 0 := by
      let fm : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
        ⟨fun x ↦ max 0 (min 1 (-(m : ℝ) * x)), by fun_prop⟩ 1 fun x y ↦ by
        change dist (max 0 (min 1 (-(m : ℝ) * x))) (max 0 (min 1 (-(m : ℝ) * y))) ≤ 1
        rw [Real.dist_eq, abs_le]
        have hx0 : 0 ≤ max (0 : ℝ) (min 1 (-(m : ℝ) * x)) := le_max_left _ _
        have hx1 : max (0 : ℝ) (min 1 (-(m : ℝ) * x)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
        have hy0 : 0 ≤ max (0 : ℝ) (min 1 (-(m : ℝ) * y)) := le_max_left _ _
        have hy1 : max (0 : ℝ) (min 1 (-(m : ℝ) * y)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
        constructor <;> linarith
      have hint_zero (n : ℕ) : ∫ x, fm x ∂(μs n : Measure ℝ) = 0 := by
        refine integral_eq_zero_of_ae ((hμs_ae n).mono fun x hx ↦ ?_)
        change max (0 : ℝ) (min 1 (-(m : ℝ) * x)) = 0
        exact max_eq_left ((min_le_right _ _).trans
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) hx))
      have hint_ν : ∫ x, fm x ∂(ν : Measure ℝ) = 0 :=
        tendsto_nhds_unique (((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
          hU_tend) fm).congr fun n ↦ hint_zero n) tendsto_const_nhds
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hle_int : (ν : Measure ℝ).real (Set.Iic (-(1 / (m : ℝ)))) ≤
          ∫ x, fm x ∂(ν : Measure ℝ) := by
        have h1 : ∫ _ in Set.Iic (-(1 / (m : ℝ))), (1 : ℝ) ∂(ν : Measure ℝ) ≤
            ∫ x in Set.Iic (-(1 / (m : ℝ))), fm x ∂(ν : Measure ℝ) := by
          refine setIntegral_mono_on (integrable_const (1 : ℝ)).integrableOn
            (fm.integrable _).integrableOn measurableSet_Iic fun x hx ↦ ?_
          change (1 : ℝ) ≤ max 0 (min 1 (-(m : ℝ) * x))
          have hmx : 1 ≤ -(m : ℝ) * x := by
            have := mul_le_mul_of_nonpos_left (Set.mem_Iic.mp hx) (by linarith : -(m : ℝ) ≤ 0)
            simpa [hm_pos.ne'] using this
          exact le_max_of_le_right (le_min le_rfl hmx)
        rw [setIntegral_const, smul_eq_mul, mul_one] at h1
        exact h1.trans (setIntegral_le_integral (fm.integrable _)
          (ae_of_all _ fun _ ↦ le_max_left _ _))
      have hreal0 : (ν : Measure ℝ).real (Set.Iic (-(1 / (m : ℝ)))) = 0 :=
        le_antisymm (hle_int.trans_eq hint_ν) measureReal_nonneg
      by_contra hne
      exact (ENNReal.toReal_pos hne (measure_ne_top _ _)).ne'
        (by simpa [measureReal_def] using hreal0)
    have huni : Set.Iio (0 : ℝ) ⊆ ⋃ m : ℕ, Set.Iic (-(1 / ((m + 1 : ℕ) : ℝ))) := fun x hx ↦ by
      have hx_lt : x < 0 := hx
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (neg_pos.mpr hx_lt)
      refine Set.mem_iUnion.mpr ⟨m, Set.mem_Iic.mpr ?_⟩
      simp only [Nat.cast_add, Nat.cast_one] at hm ⊢; linarith
    exact measure_mono_null huni (measure_iUnion_null fun m ↦ hstep (m + 1) (by omega))
  have hν_ae : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x :=
    ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_le.mp hx) hν_nn)
  refine ProbabilityMeasure.toMeasure_injective
    (ext_of_laplace_nonneg' hν_nn hμ_nn fun lam hlam ↦ ?_)
  let glam : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ Real.exp (-lam * max x 0), by fun_prop⟩ 1 fun x y ↦ by
    change dist (Real.exp (-lam * max x 0)) (Real.exp (-lam * max y 0)) ≤ 1
    rw [Real.dist_eq, abs_le]
    have hx0 : 0 < Real.exp (-lam * max x 0) := Real.exp_pos _
    have hx1 : Real.exp (-lam * max x 0) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) (le_max_right _ _))
    have hy0 : 0 < Real.exp (-lam * max y 0) := Real.exp_pos _
    have hy1 : Real.exp (-lam * max y 0) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) (le_max_right _ _))
    constructor <;> linarith
  have h_eq_n (n : ℕ) :
      ∫ x, glam x ∂(μs n : Measure ℝ) = ∫ x, Real.exp (-lam * x) ∂(μs n : Measure ℝ) :=
    integral_congr_ae ((hμs_ae n).mono fun x hx ↦ by
      change Real.exp (-lam * max x 0) = Real.exp (-lam * x); rw [max_eq_left hx])
  have h_eq_ν : ∫ x, glam x ∂(ν : Measure ℝ) = ∫ x, Real.exp (-lam * x) ∂(ν : Measure ℝ) :=
    integral_congr_ae (hν_ae.mono fun x hx ↦ by
      change Real.exp (-lam * max x 0) = Real.exp (-lam * x); rw [max_eq_left hx])
  have h_U := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hU_tend) glam).congr
    fun n ↦ h_eq_n n
  have h_lap_μ : Tendsto (fun n ↦ ∫ x, Real.exp (-lam * x) ∂(μs n : Measure ℝ)) U
      (𝓝 (∫ x, Real.exp (-lam * x) ∂(μ : Measure ℝ))) :=
    ((hlap lam hlam).congr fun n ↦ (hmap_lap n lam).symm).mono_left hU |>.trans_eq
      (congrArg 𝓝 (hmap_Z lam).symm)
  rw [← h_eq_ν]
  exact tendsto_nhds_unique h_U h_lap_μ

/-- Abelian Laplace-transform asymptotic at `s → 0⁺` for `0 < α < 1`:
`(1 - E[exp(-s Δ₁)]) / (s^α * tailFactor μ α s⁻¹) → Γ(1 - α)`. -/
theorem HasHeavyTail.tendsto_one_sub_laplace_div_rpow_alpha {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) (hα1 : α < 1) :
    Tendsto (fun s : ℝ ↦
        (1 - ∫ x, Real.exp (-s * x) ∂μ) / (s ^ α * tailFactor μ α s⁻¹))
      (𝓝[>] 0) (𝓝 (Real.Gamma (1 - α))) := by
  have := h.isProbabilityMeasure
  have hμ0 : μ (Set.Iio 0) = 0 := measure_mono_null Set.Iio_subset_Iic_self h.measure_Iic_zero
  have hloc : LocallyIntegrableOn (fun t : ℝ ↦ μ.real (Set.Ioi t)) (Set.Ici 0) volume := by
    refine (locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed).mpr fun K _ hK ↦ ?_
    exact ((integrableOn_const (C := 1) (hs := hK.measure_lt_top.ne)).mono'
      (Antitone.measurable fun _ _ hxy ↦ measureReal_mono fun _ hz ↦
        hxy.trans_lt hz).aestronglyMeasurable
      (ae_restrict_mem hK.measurableSet |>.mono fun _ _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ))
  have heq_tf : (fun t : ℝ ↦ μ.real (Set.Ioi t)) ~[atTop]
      (fun t : ℝ ↦ t ^ (-α) * tailFactor μ α t) :=
    h.isEquivalent_measureReal_Ioi.trans (EventuallyEq.isEquivalent <|
      (eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ by
        dsimp only; rw [h.eq_tailFactor_of_one_le ht])
  have hlim_tf : Tendsto (fun t : ℝ ↦ μ.real (Set.Ioi t) / (t ^ (-α) * tailFactor μ α t))
      atTop (𝓝 1) := by
    refine (isEquivalent_iff_tendsto_one ?_).mp heq_tf
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (h.isSlowlyVarying_tailFactor).eventually_ne_zero] with t ht hLt
    exact mul_ne_zero (Real.rpow_pos_of_pos ht _).ne' hLt
  have hab := (h.isSlowlyVarying_tailFactor).tendsto_integral_exp_neg_mul_div
    (measurable_tailFactor μ α) (by linarith : -1 < -α) hloc hlim_tf
  rw [one_mul, show (-α + 1 : ℝ) = 1 - α by ring] at hab
  refine hab.congr' (eventually_mem_nhdsWithin.mono fun s (hs : 0 < s) ↦ ?_)
  dsimp only
  rw [Measure.setIntegral_Ioi_exp_neg_mul_measureReal_Ioi hμ0 hs]
  have hs_pow : s ^ (-(1 - α)) * s = s ^ α := by
    calc s ^ (-(1 - α)) * s = s ^ (α - 1) * s ^ (1 : ℝ) := by
          rw [Real.rpow_one, show -(1 - α) = α - 1 by ring]
      _ = s ^ (α - 1 + 1) := (Real.rpow_add hs _ _).symm
      _ = s ^ α := by ring_nf
  rw [div_div, mul_comm s, mul_assoc (s ^ (-(1 - α))), mul_comm (tailFactor μ α s⁻¹) s,
    ← mul_assoc, hs_pow]

private lemma renewalQuantile_nonneg_all {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (h : HasHeavyTail μ α ℓ) (n : ℕ) : 0 ≤ renewalQuantile μ n := by
  have := h.isProbabilityMeasure; have hcdf := ProbabilityTheory.isCdf_cdf μ
  rcases n with _ | _ | m
  · have hemp : {x : ℝ | 1 - ((0 : ℕ) : ℝ)⁻¹ ≤ ProbabilityTheory.cdf μ x} = ∅ := by
      ext x; simp only [Nat.cast_zero, inv_zero, sub_zero, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_le]
      have hpos : 0 < μ.real (Set.Ioi x) := h.measureReal_Ioi_pos x
      have hcompl : μ.real (Set.Ioi x) + ProbabilityTheory.cdf μ x = 1 := by
        rw [ProbabilityTheory.cdf_eq_real, ← Set.compl_Iic,
          measureReal_compl measurableSet_Iic, probReal_univ]; ring
      linarith
    rw [renewalQuantile_def, ProbabilityTheory.genInvCdf_apply, hemp, Real.sInf_empty]
  · rw [renewalQuantile_def, hcdf.genInvCdf_of_nonpos (by simp)]
  · exact (h.renewalQuantile_pos (by omega)).le

/-- Parametrized stable attraction for `0 < α < 1`: for any `k : ℕ → ℕ` with `(k n : ℝ) / n → s`
(`0 ≤ s`) and any unit-Laplace `α`-stable subordinator `L`,
`T_{k n} / b_n →^d Γ(1 - α)^{1/α} L_s`. -/
theorem tendstoInDistribution_renewalWalk_div_gamma_seq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℕ → Ω → ℝ}
    {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (hindep : iIndepFun Δ P) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hlaw : ∀ j, HasLaw (Δ j) μ P) (hht : HasHeavyTail μ α ℓ) (hα1 : α < 1)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {L : ℝ → Ω' → ℝ} (hL : IsUnitAlphaStableSubordinator P' L α)
    {k : ℕ → ℕ} {s : ℝ} (hs : 0 ≤ s)
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 s)) :
    TendstoInDistribution (fun n ω ↦ renewalWalk Δ (k n) ω / renewalQuantile μ n)
      atTop (fun ω' ↦ Real.Gamma (1 - α) ^ (1 / α) * L s ω') (fun _ ↦ P) P' := by
  have := hht.isProbabilityMeasure
  have hΓ_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hX_meas (n : ℕ) : Measurable (fun ω ↦ renewalWalk Δ (k n) ω / renewalQuantile μ n) :=
    (measurable_renewalWalk hΔ_meas (k n)).div_const _
  have hZ_meas : Measurable (fun ω' ↦ Real.Gamma (1 - α) ^ (1 / α) * L s ω') :=
    (hL.measurable_eval hs).const_mul _
  have hΔ_nn (j : ℕ) : ∀ᵐ ω ∂P, 0 ≤ Δ j ω := by
    have := (hlaw j).map_eq ▸ hht.measure_Iic_zero
    rw [Measure.map_apply (hΔ_meas j) measurableSet_Iic, measure_eq_zero_iff_ae_notMem] at this
    exact this.mono fun _ hω ↦ (not_le.mp hω).le
  have hX_nn (n : ℕ) : 0 ≤ᵐ[P] (fun ω ↦ renewalWalk Δ (k n) ω / renewalQuantile μ n) := by
    have hall : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range (k n), 0 ≤ Δ j ω :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ ↦ hΔ_nn j
    exact hall.mono fun ω hω ↦ div_nonneg (Finset.sum_nonneg fun j hj ↦ hω j hj)
      (renewalQuantile_nonneg_all hht n)
  have hZ_nn : 0 ≤ᵐ[P'] (fun ω' ↦ Real.Gamma (1 - α) ^ (1 / α) * L s ω') :=
    ae_of_all _ fun ω' ↦ mul_nonneg (Real.rpow_nonneg hΓ_pos.le _) (hL.nonneg ω' hs)
  refine tendstoInDistribution_of_tendsto_laplaceTransform (fun _ ↦ P) P' hX_meas hZ_meas
    hX_nn hZ_nn fun lam hlam ↦ ?_
  have hZ_lap : ∫ ω', Real.exp (-lam * (Real.Gamma (1 - α) ^ (1 / α) * L s ω')) ∂P' =
      Real.exp (-s * Real.Gamma (1 - α) * lam ^ α) := by
    have heq : (fun ω' ↦ Real.exp (-lam * (Real.Gamma (1 - α) ^ (1 / α) * L s ω'))) =
        fun ω' ↦ Real.exp (-(lam * Real.Gamma (1 - α) ^ (1 / α)) * L s ω') := by
      ext ω'; ring_nf
    rw [heq, hL.laplace hs (mul_nonneg hlam (Real.rpow_nonneg hΓ_pos.le _)),
      Real.mul_rpow hlam (Real.rpow_nonneg hΓ_pos.le _),
      ← Real.rpow_mul hΓ_pos.le, one_div_mul_cancel hht.alpha_pos.ne', Real.rpow_one]
    congr 1; ring
  rw [hZ_lap]
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp only [neg_zero, zero_mul, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
    rw [Real.zero_rpow hht.alpha_pos.ne', mul_zero, Real.exp_zero]
    exact tendsto_const_nhds
  have hX_lap (n : ℕ) (hn : 2 ≤ n) :
      ∫ ω, Real.exp (-lam * (renewalWalk Δ (k n) ω / renewalQuantile μ n)) ∂P =
        (∫ x, Real.exp (-(lam / renewalQuantile μ n) * x) ∂μ) ^ (k n) := by
    have hbn_pos := hht.renewalQuantile_pos hn
    let f (j : ℕ) (ω : Ω) : ℝ := Real.exp (-(lam / renewalQuantile μ n) * Δ j ω)
    have heq_rw : (fun ω ↦ Real.exp (-lam * (renewalWalk Δ (k n) ω / renewalQuantile μ n))) =
        fun ω ↦ ∏ j : Finset.range (k n), (Finset.range (k n)).restrict f j ω := by
      ext ω
      rw [Finset.restrict_def, Finset.prod_coe_sort (Finset.range (k n)) (fun j ↦ f j ω)]
      change Real.exp (-lam * ((∑ j ∈ Finset.range (k n), Δ j ω) / renewalQuantile μ n)) = _
      rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← Real.exp_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq_rw]
    have hf_indep : iIndepFun f P :=
      hindep.comp (fun _ x ↦ Real.exp (-(lam / renewalQuantile μ n) * x)) (fun _ ↦ by fun_prop)
    have hf_int (j : ℕ) : Integrable (f j) P :=
      (integrable_const (1 : ℝ)).mono' ((by fun_prop : Measurable fun x ↦
        Real.exp (-(lam / renewalQuantile μ n) * x)).comp (hΔ_meas j)).aestronglyMeasurable
        ((hΔ_nn j).mono fun ω hω ↦ by
          dsimp only [f]; rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_pos hlam_pos hbn_pos).le) hω)
    rw [(hf_indep.restrict (Finset.range (k n))).integral_fun_prod_eq_prod_integral
      (fun j ↦ (hf_int j.1).aestronglyMeasurable)]
    have h_each (j : Finset.range (k n)) :
        ∫ ω, f j.1 ω ∂P = ∫ x, Real.exp (-(lam / renewalQuantile μ n) * x) ∂μ := by
      calc ∫ ω, f j.1 ω ∂P
          = ∫ x, Real.exp (-(lam / renewalQuantile μ n) * x) ∂(P.map (Δ j.1)) :=
            (integral_map (hΔ_meas j.1).aemeasurable
              ((continuous_const.mul continuous_id).rexp.measurable.aestronglyMeasurable)).symm
        _ = ∫ x, Real.exp (-(lam / renewalQuantile μ n) * x) ∂μ := by rw [(hlaw j.1).map_eq]
    simp_rw [Finset.restrict_def, h_each, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_range]
  have hAb := hht.tendsto_one_sub_laplace_div_rpow_alpha hα1
  have hb_top := hht.tendsto_renewalQuantile_atTop
  have h_s_lim : Tendsto (fun n : ℕ ↦ lam / renewalQuantile μ n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop hb_top)
      ((eventually_ge_atTop 2).mono fun n hn ↦ div_pos hlam_pos (hht.renewalQuantile_pos hn))
  have hAb_n := hAb.comp h_s_lim
  have hq_lim := hht.tendsto_natCast_mul_rpow_neg_mul_ell_renewalQuantile
  have hL_ratio : Tendsto (fun n : ℕ ↦
      tailFactor μ α (renewalQuantile μ n / lam) / ℓ (renewalQuantile μ n)) atTop (𝓝 1) := by
    have hL_div := (hht.isSlowlyVarying_tailFactor.tendsto_div (inv_pos.mpr hlam_pos)).comp hb_top
    refine hL_div.congr' ?_
    filter_upwards [eventually_ge_atTop 2,
      hb_top.eventually (eventually_ge_atTop (max 1 lam))] with n _ hbn_max
    have hbn1 : 1 ≤ renewalQuantile μ n := (le_max_left 1 lam).trans hbn_max
    simp only [Function.comp_apply]
    rw [← hht.eq_tailFactor_of_one_le hbn1, mul_comm lam⁻¹, ← div_eq_mul_inv]
  have h_n_diff : Tendsto (fun n : ℕ ↦
      (n : ℝ) * (1 - ∫ x, Real.exp (-(lam / renewalQuantile μ n) * x) ∂μ))
      atTop (𝓝 (Real.Gamma (1 - α) * lam ^ α)) := by
    have hprod := ((hAb_n.mul hq_lim).mul hL_ratio).mul (tendsto_const_nhds (x := lam ^ α))
    rw [mul_one, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2,
      hb_top.eventually (eventually_ge_atTop (max 1 lam))] with n hn2 hbn_max
    have hbn_pos : 0 < renewalQuantile μ n := hht.renewalQuantile_pos hn2
    have hbn1 : 1 ≤ renewalQuantile μ n := (le_max_left 1 lam).trans hbn_max
    have hbn_lam : 1 ≤ renewalQuantile μ n / lam :=
      (one_le_div hlam_pos).mpr ((le_max_right 1 lam).trans hbn_max)
    have hℓ_ne : ℓ (renewalQuantile μ n) ≠ 0 := (hht.slowlyVarying_pos hbn1).ne'
    have htf_ne : tailFactor μ α (renewalQuantile μ n / lam) ≠ 0 :=
      (hht.eq_tailFactor_of_one_le hbn_lam ▸ hht.slowlyVarying_pos hbn_lam).ne'
    have hs_pos : 0 < lam / renewalQuantile μ n := div_pos hlam_pos hbn_pos
    simp only [Function.comp_apply, inv_div]
    rw [Real.div_rpow hlam_pos.le hbn_pos.le, Real.rpow_neg hbn_pos.le]
    field_simp [hs_pos.ne', hℓ_ne, htf_ne, (Real.rpow_pos_of_pos hbn_pos α).ne',
      (Real.rpow_pos_of_pos hlam_pos α).ne']
  have h_k_diff : Tendsto (fun n : ℕ ↦
      (k n : ℝ) * (1 - ∫ x, Real.exp (-(lam / renewalQuantile μ n) * x) ∂μ))
      atTop (𝓝 (s * Real.Gamma (1 - α) * lam ^ α)) := by
    have h1 := hk.mul h_n_diff
    rw [← mul_assoc] at h1
    refine h1.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    field_simp [hn_pos.ne']
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [neg_zero, zero_mul, zero_mul, Real.exp_zero]
    rw [zero_mul, zero_mul] at h_k_diff
    have hμ0_ae : ∀ᵐ x ∂μ, 0 ≤ x :=
      ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_le.mp hx)
        (measure_mono_null Set.Iio_subset_Iic_self hht.measure_Iic_zero))
    have h01 (n : ℕ) (hn : 2 ≤ n) :
        0 ≤ ∫ x, Real.exp (-(lam / renewalQuantile μ n) * x) ∂μ ∧
          ∫ x, Real.exp (-(lam / renewalQuantile μ n) * x) ∂μ ≤ 1 := by
      have hexp_int : Integrable (fun x : ℝ ↦ Real.exp (-(lam / renewalQuantile μ n) * x)) μ :=
        (integrable_const (1 : ℝ)).mono'
          (by fun_prop : Measurable fun x : ℝ ↦
            Real.exp (-(lam / renewalQuantile μ n) * x)).aestronglyMeasurable
          (hμ0_ae.mono fun x hx ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
            exact mul_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (div_pos hlam_pos (hht.renewalQuantile_pos hn)).le) hx)
      refine ⟨integral_nonneg fun _ ↦ (Real.exp_pos _).le, ?_⟩
      calc ∫ x, Real.exp (-(lam / renewalQuantile μ n) * x) ∂μ
          ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ := integral_mono_ae hexp_int (integrable_const 1)
            (hμ0_ae.mono fun x hx ↦ Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
              (neg_nonpos.mpr (div_pos hlam_pos (hht.renewalQuantile_pos hn)).le) hx))
        _ = 1 := by simp
    have h_sub_one : Tendsto (fun n : ℕ ↦
        1 - (k n : ℝ) * (1 - ∫ x, Real.exp (-(lam / renewalQuantile μ n) * x) ∂μ))
        atTop (𝓝 1) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h_k_diff
      rwa [sub_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_sub_one tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      rw [hX_lap n hn]
      let p : ℝ := ∫ x, Real.exp (-(lam / renewalQuantile μ n) * x) ∂μ
      have hbern : 1 + (k n : ℝ) * (-(1 - p)) ≤ (1 + -(1 - p)) ^ (k n) :=
        one_add_mul_le_pow (by linarith [h01 n hn]) (k n)
      rw [show 1 + -(1 - p) = p by ring,
        show 1 + (k n : ℝ) * -(1 - p) = 1 - (k n : ℝ) * (1 - p) by ring] at hbern
      exact hbern
    · filter_upwards [eventually_ge_atTop 2] with n hn
      rw [hX_lap n hn]
      exact pow_le_one₀ (h01 n hn).1 (h01 n hn).2
  · have hk_top : Tendsto k atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((hk.eventually (lt_mem_nhds (half_lt_self hs_pos))).and
          (eventually_ge_atTop (Nat.ceil ((2 * (M : ℝ)) / s))))
      refine ⟨max 1 N, fun n hn ↦ ?_⟩
      obtain ⟨hfrac, hn_big⟩ := hN n ((le_max_right 1 N).trans hn)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast ((le_max_left 1 N).trans hn)
      have h1 : (M : ℝ) ≤ (s / 2) * n := by
        have hM_le : (2 * (M : ℝ)) / s ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn_big)
        linarith [(div_le_iff₀ hs_pos).mp hM_le]
      have h2 : (s / 2) * n < (k n : ℝ) := (lt_div_iff₀ hn_pos).mp hfrac
      exact_mod_cast (h1.trans_lt h2).le
    let c := s * Real.Gamma (1 - α) * lam ^ α
    have hexp_lim : Tendsto (fun n : ℕ ↦
        (∫ x, Real.exp (-(lam / renewalQuantile μ n) * x) ∂μ) ^ (k n)) atTop
        (𝓝 (Real.exp (-c))) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      have hcont : ContinuousAt (fun x : ℝ ↦ Real.exp (-x)) c :=
        Real.continuous_exp.continuousAt.comp continuous_neg.continuousAt
      obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp hcont η hη
      have hlo := (Real.tendsto_one_add_div_pow_exp (-(c + ε / 2))).comp hk_top
      have hhi := (Real.tendsto_one_add_div_pow_exp (-(c - ε / 2))).comp hk_top
      have hd_lo : dist (Real.exp (-(c + ε / 2))) (Real.exp (-c)) < η := by
        apply hball; rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
        linarith
      have hd_hi : dist (Real.exp (-(c - ε / 2))) (Real.exp (-c)) < η := by
        apply hball; rw [Real.dist_eq, show c - ε / 2 - c = -(ε / 2) by ring,
          abs_neg, abs_of_pos (half_pos hε)]
        linarith
      rw [Real.dist_eq, abs_lt] at hd_lo hd_hi
      have hk_big := hk_top.eventually (eventually_ge_atTop (Nat.ceil |c + ε / 2| + 1))
      filter_upwards [h_k_diff.eventually (Metric.ball_mem_nhds c (half_pos hε)),
        hk_big, hlo.eventually (lt_mem_nhds (by linarith : Real.exp (-c) - η < _)),
        hhi.eventually (gt_mem_nhds (by linarith : _ < Real.exp (-c) + η))]
        with n h_diff_mem hk_ge hlo_lt hhi_lt
      have h_diff : dist ((k n : ℝ) * (1 - ∫ x, Real.exp (-(lam / renewalQuantile μ n) * x) ∂μ))
          c < ε / 2 := h_diff_mem
      rw [Real.dist_eq, abs_lt] at h_diff
      have hk_pos : (0 : ℝ) < k n := by exact_mod_cast (by omega : 0 < k n)
      have hnn : 0 ≤ 1 + (-(c + ε / 2)) / (k n : ℝ) := by
        have h1 : c + ε / 2 ≤ (k n : ℝ) := (le_abs_self _).trans
          ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil |c + ε / 2| ≤ k n)))
        have hdiv : (c + ε / 2) / (k n : ℝ) ≤ 1 := (div_le_one hk_pos).mpr h1
        rw [neg_div]; linarith
      let p : ℝ := ∫ x, Real.exp (-(lam / renewalQuantile μ n) * x) ∂μ
      have h1p_eq : p = 1 - ((k n : ℝ) * (1 - p)) / (k n : ℝ) := by
        field_simp [hk_pos.ne']; ring
      have hle1 : 1 + (-(c + ε / 2)) / (k n : ℝ) ≤ p := by
        have hdiv : ((k n : ℝ) * (1 - p)) / (k n : ℝ) ≤ (c + ε / 2) / (k n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith [h_diff.2]) hk_pos.le
        rw [h1p_eq, neg_div]; linarith
      have hle2 : p ≤ 1 + (-(c - ε / 2)) / (k n : ℝ) := by
        have hdiv : (c - ε / 2) / (k n : ℝ) ≤ ((k n : ℝ) * (1 - p)) / (k n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith [h_diff.1]) hk_pos.le
        rw [h1p_eq, neg_div]; linarith
      have hp1 := pow_le_pow_left₀ hnn hle1 (k n)
      have hp2 := pow_le_pow_left₀ (hnn.trans hle1) hle2 (k n)
      change dist (p ^ k n) (Real.exp (-c)) < η
      change Real.exp (-c) - η < (1 + -(c + ε / 2) / (k n : ℝ)) ^ k n at hlo_lt
      change (1 + -(c - ε / 2) / (k n : ℝ)) ^ k n < Real.exp (-c) + η at hhi_lt
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have heq_neg : -s * Real.Gamma (1 - α) * lam ^ α = -c := by dsimp only [c]; ring
    rw [heq_neg]
    exact hexp_lim.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ (hX_lap n hn).symm)

/-- One-dimensional stable attraction for `0 < α < 1`:
`T_n / b_n →^d Γ(1 - α)^{1/α} L_1`. -/
theorem tendstoInDistribution_renewalWalk_div_gamma
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℕ → Ω → ℝ}
    {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (hindep : iIndepFun Δ P) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hlaw : ∀ j, HasLaw (Δ j) μ P) (hht : HasHeavyTail μ α ℓ) (hα1 : α < 1)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {L : ℝ → Ω' → ℝ} (hL : IsUnitAlphaStableSubordinator P' L α) :
    TendstoInDistribution (fun n ω ↦ renewalWalk Δ n ω / renewalQuantile μ n)
      atTop (fun ω' ↦ Real.Gamma (1 - α) ^ (1 / α) * L 1 ω') (fun _ ↦ P) P' :=
  tendstoInDistribution_renewalWalk_div_gamma_seq hindep hΔ_meas hlaw hht hα1 hL zero_le_one
    (tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      exact (div_self hne).symm))

/-- Scaled unit-Laplace form of one-dimensional stable attraction (`0 < α < 1`). -/
theorem tendstoInDistribution_renewalWalk_div_unit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℕ → Ω → ℝ}
    {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (hindep : iIndepFun Δ P) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hlaw : ∀ j, HasLaw (Δ j) μ P) (hht : HasHeavyTail μ α ℓ) (hα1 : α < 1) :
    TendstoInDistribution
      (fun n ω ↦ renewalWalk Δ n ω / (Real.Gamma (1 - α) ^ (1 / α) * renewalQuantile μ n))
      atTop (fun ω' ↦ stableSubordinator α 1 ω') (fun _ ↦ P) (stableSubordinatorProb α) := by
  have hL := isUnitAlphaStableSubordinator_stableSubordinator hht.alpha_pos hα1
  let c : ℝ := Real.Gamma (1 - α) ^ (1 / α)
  have hc : 0 < c := Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)) _
  have h1 := (tendstoInDistribution_renewalWalk_div_gamma hindep hΔ_meas hlaw hht hα1
    hL).continuous_comp (continuous_const.mul continuous_id : Continuous fun x : ℝ ↦ c⁻¹ * x)
  refine h1.congr (fun n ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun ω' ↦ ?_)
  · dsimp only [Function.comp_apply, Pi.mul_apply, id_eq, c]
    have hne : Real.Gamma (1 - α) ^ (1 / α) ≠ 0 := hc.ne'
    field_simp [hne]
  · dsimp only [Function.comp_apply, Pi.mul_apply, id_eq, c]
    have hne : Real.Gamma (1 - α) ^ (1 / α) ≠ 0 := hc.ne'
    field_simp [hne]

/-- Finite-dimensional stable attraction for `0 < α < 1`: for any finite grid
`t : Fin m → ℝ` with `∀ i, 0 ≤ t i`,
`(T_{⌊n t_i⌋}/b_n)_{i} →^d (Γ(1 - α)^{1/α} L_{t_i})_{i}`. -/
theorem tendstoInDistribution_renewalWalk_fidi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℕ → Ω → ℝ}
    {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (hindep : iIndepFun Δ P) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hlaw : ∀ j, HasLaw (Δ j) μ P) (hht : HasHeavyTail μ α ℓ) (hα1 : α < 1)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {L : ℝ → Ω' → ℝ} (hL : IsUnitAlphaStableSubordinator P' L α)
    {m : ℕ} (t : Fin m → ℝ) (ht : ∀ i, 0 ≤ t i) :
    TendstoInDistribution
      (fun (n : ℕ) ω (i : Fin m) ↦ renewalWalk Δ ⌊(n : ℝ) * t i⌋₊ ω / renewalQuantile μ n)
      atTop (fun ω' (i : Fin m) ↦ Real.Gamma (1 - α) ^ (1 / α) * L (t i) ω') (fun _ ↦ P) P' := by
  let σ : Equiv.Perm (Fin m) := Tuple.sort t
  let t' : Fin m → ℝ := t ∘ σ
  have ht'_mono : Monotone t' := Tuple.monotone_sort t
  have ht'_nn : ∀ i, 0 ≤ t' i := fun i ↦ ht (σ i)
  let sPrev (i : Fin m) : ℝ := if h : i.1 = 0 then 0 else t' ⟨i.1 - 1, by omega⟩
  let kPrev (n : ℕ) (i : Fin m) : ℕ :=
    if h : i.1 = 0 then 0 else ⌊(n : ℝ) * t' ⟨i.1 - 1, by omega⟩⌋₊
  let kCurr (n : ℕ) (i : Fin m) : ℕ := ⌊(n : ℝ) * t' i⌋₊
  have hsPrev_le (i : Fin m) : sPrev i ≤ t' i := by
    dsimp only [sPrev]; split_ifs with hi0
    · exact ht'_nn i
    · exact ht'_mono (Fin.mk_le_mk.mpr (by omega))
  have hkPrev_le (n : ℕ) (i : Fin m) : kPrev n i ≤ kCurr n i := by
    dsimp only [kPrev, kCurr]; split_ifs with hi0
    · exact Nat.zero_le _
    · exact Nat.floor_mono (mul_le_mul_of_nonneg_left (ht'_mono (Fin.mk_le_mk.mpr (by omega)))
        (Nat.cast_nonneg n))
  let Vn (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun q : Fin m ↦ renewalWalk Δ (kCurr n q) ω / renewalQuantile μ n)
  let Yvec (ω' : Ω') : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 (fun q : Fin m ↦ Real.Gamma (1 - α) ^ (1 / α) * L (t' q) ω')
  have hVn_meas (n : ℕ) : Measurable (Vn n) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun q ↦
      (measurable_renewalWalk hΔ_meas _).div_const _)
  have hYvec_meas : Measurable Yvec :=
    (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun q ↦
      (hL.measurable_eval (ht'_nn q)).const_mul _)
  have hLp : TendstoInDistribution Vn atTop Yvec (fun _ ↦ P) P' := by
    refine TendstoInDistribution.of_tendsto_charFun (fun n ↦ (hVn_meas n).aemeasurable)
      hYvec_meas.aemeasurable fun ξ ↦ ?_
    let η (i : Fin m) : ℝ := ∑ q ∈ Finset.univ.filter (fun q : Fin m ↦ i ≤ q), ξ q
    let u : Fin (m + 1) → ℝ≥0 := fun k ↦
      if hk0 : k.1 = 0 then 0 else Real.toNNReal (t' ⟨k.1 - 1, by omega⟩)
    have hu_coe_pos {k : Fin (m + 1)} (hk0 : k.1 ≠ 0) :
        (u k : ℝ) = t' ⟨k.1 - 1, by omega⟩ := by
      have h_eq : u k = Real.toNNReal (t' ⟨k.1 - 1, by omega⟩) := by
        simp only [u, hk0, ↓reduceDIte]
      rw [h_eq, Real.coe_toNNReal _ (ht'_nn _)]
    have hu_coe_zero {k : Fin (m + 1)} (hk0 : k.1 = 0) : (u k : ℝ) = 0 := by
      have h_eq : u k = 0 := by simp only [u, hk0, ↓reduceDIte]
      rw [h_eq, NNReal.coe_zero]
    have hu_mono : Monotone u := fun a b hab ↦ by
      rw [← NNReal.coe_le_coe]
      by_cases ha0 : a.1 = 0
      · rw [hu_coe_zero ha0]; exact NNReal.coe_nonneg _
      · have hb0 : b.1 ≠ 0 := by have := Fin.le_def.mp hab; omega
        rw [hu_coe_pos ha0, hu_coe_pos hb0]
        exact ht'_mono (Fin.mk_le_mk.mpr (by have := Fin.le_def.mp hab; omega))
    have hL_indep := hL.isLevyProcess.hasIndepIncrements m u hu_mono
    have hL_inc_eq (i : Fin m) (ω' : Ω') :
        L (u i.succ : ℝ) ω' - L (u i.castSucc : ℝ) ω' = L (t' i) ω' - L (sPrev i) ω' := by
      have h1 : (u i.succ : ℝ) = t' i := by
        rw [hu_coe_pos (by simp [Fin.val_succ])]; congr 1
      have h2 : (u i.castSucc : ℝ) = sPrev i := by
        by_cases hi0 : i.1 = 0
        · have hc0 : (i.castSucc : Fin (m + 1)).1 = 0 := by simpa [Fin.val_castSucc] using hi0
          rw [hu_coe_zero hc0]; dsimp only [sPrev]
          exact (dite_eq_left_iff.mpr fun h ↦ absurd hi0 h).symm
        · have hc0 : (i.castSucc : Fin (m + 1)).1 ≠ 0 := by simpa [Fin.val_castSucc] using hi0
          rw [hu_coe_pos hc0]; dsimp only [sPrev]
          exact (dite_eq_right_iff.mpr fun h ↦ absurd h hi0).symm
      rw [h1, h2]
    have hY_charFun : charFun (P'.map Yvec) ξ =
        ∏ i : Fin m, charFun (P'.map (fun ω' ↦
          η i * (Real.Gamma (1 - α) ^ (1 / α) * (L (t' i) ω' - L (sPrev i) ω')))) 1 := by
      rw [charFun_map_eq_charFun_map_inner_one hYvec_meas.aemeasurable ξ]
      have hsum_eq : (fun ω' : Ω' ↦ ⟪Yvec ω', ξ⟫) = fun ω' ↦
          ∑ i : Fin m, η i * (Real.Gamma (1 - α) ^ (1 / α) *
            (L (u i.succ : ℝ) ω' - L (u i.castSucc : ℝ) ω')) := by
        ext ω'
        have htele (q : Fin m) : L (t' q) ω' =
            ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i ≤ q),
              (L (u i.succ : ℝ) ω' - L (u i.castSucc : ℝ) ω') := by
          have hs_filt : Finset.univ.filter (fun i : Fin m ↦ i ≤ q) =
              Finset.univ.filter (fun i : Fin m ↦ i.1 < q.1 + 1) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.le_def, Nat.lt_succ_iff]
          rw [hs_filt]
          have hfin_tele : ∀ r (hr : r ≤ m),
              ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < r),
                (L (u i.succ : ℝ) ω' - L (u i.castSucc : ℝ) ω') =
                L (u ⟨r, Nat.lt_succ_of_le hr⟩ : ℝ) ω' - L (u 0 : ℝ) ω' := by
            intro r; induction r with
            | zero => intro _; simp
            | succ r ih =>
              intro hr
              have h_ins : Finset.univ.filter (fun i : Fin m ↦ i.1 < r + 1) =
                  insert ⟨r, hr⟩ (Finset.univ.filter (fun i : Fin m ↦ i.1 < r)) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_insert, Fin.ext_iff]; omega
              rw [h_ins, Finset.sum_insert (by simp), ih (Nat.le_of_lt hr)]
              change (L (u ⟨r + 1, Nat.succ_lt_succ hr⟩ : ℝ) ω' -
                L (u ⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hr)⟩ : ℝ) ω') +
                (L (u ⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hr)⟩ : ℝ) ω' - L (u 0 : ℝ) ω') = _
              ring
          rw [hfin_tele (q.1 + 1) q.isLt, hu_coe_zero (k := 0) rfl,
            hu_coe_pos (Nat.succ_ne_zero q.1), hL.zero_apply ω', sub_zero]
          congr 2
        rw [PiLp.inner_apply]
        dsimp only [Yvec, PiLp.toLp_apply]
        simp_rw [RCLike.inner_apply, conj_trivial, htele]
        have hswap : (∑ q : Fin m, ξ q * (Real.Gamma (1 - α) ^ (1 / α) *
              ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i ≤ q),
                (L (u i.succ : ℝ) ω' - L (u i.castSucc : ℝ) ω'))) =
            ∑ q : Fin m, ∑ i : Fin m, if i ≤ q then
              ξ q * (Real.Gamma (1 - α) ^ (1 / α) *
                (L (u i.succ : ℝ) ω' - L (u i.castSucc : ℝ) ω')) else 0 := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
        rw [hswap, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [η]; rw [Finset.sum_mul, Finset.sum_filter]
      rw [hsum_eq]
      let Z' (i : Fin m) (ω' : Ω') : ℝ :=
        η i * (Real.Gamma (1 - α) ^ (1 / α) * (L (u i.succ : ℝ) ω' - L (u i.castSucc : ℝ) ω'))
      have hZ'_indep : iIndepFun Z' P' :=
        hL_indep.comp (fun i x ↦ η i * (Real.Gamma (1 - α) ^ (1 / α) * x)) (fun _ ↦ by fun_prop)
      have hZ'_meas (i : Fin m) : AEMeasurable (Z' i) P' :=
        ((((hL.measurable_eval (u i.succ).2).sub (hL.measurable_eval (u i.castSucc).2)).const_mul
          _).const_mul _).aemeasurable
      have hprod_fn := congrFun (hZ'_indep.charFun_map_fun_sum_eq_prod hZ'_meas) 1
      rw [Finset.prod_apply] at hprod_fn
      rw [hprod_fn]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [Z', hL_inc_eq]
    have hV_charFun (n : ℕ) : charFun (P.map (Vn n)) ξ =
        ∏ i : Fin m, charFun (P.map (fun ω ↦
          η i * (renewalWalk Δ (kCurr n i - kPrev n i) ω / renewalQuantile μ n))) 1 := by
      rw [charFun_map_eq_charFun_map_inner_one (hVn_meas n).aemeasurable ξ]
      let B (i : Fin m) : Finset ℕ := Finset.Ico (kPrev n i) (kCurr n i)
      have hB_disj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint B := by
        intro i _ j _ hij
        refine Finset.disjoint_left.mpr fun a ha hb ↦ ?_
        rw [Finset.mem_Ico] at ha hb
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hle : kCurr n i ≤ kPrev n j := by
            have hij_lt : i.1 < j.1 := Fin.lt_def.mp hlt
            dsimp only [kPrev, kCurr]; split_ifs with hj0
            · omega
            · exact Nat.floor_mono (mul_le_mul_of_nonneg_left
                (ht'_mono (Fin.mk_le_mk.mpr (by omega))) (Nat.cast_nonneg n))
          omega
        · have hle : kCurr n j ≤ kPrev n i := by
            have hij_gt : j.1 < i.1 := Fin.lt_def.mp hgt
            dsimp only [kPrev, kCurr]; split_ifs with hi0
            · omega
            · exact Nat.floor_mono (mul_le_mul_of_nonneg_left
                (ht'_mono (Fin.mk_le_mk.mpr (by omega))) (Nat.cast_nonneg n))
          omega
      let coeff (j : ℕ) : ℝ :=
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ j ∈ B i), η i / renewalQuantile μ n
      have hcoeff_mem (i : Fin m) {j : ℕ} (hj : j ∈ B i) :
          coeff j = η i / renewalQuantile μ n := by
        dsimp only [coeff]
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)]
        intro i' hi' hne
        exact absurd (Finset.disjoint_left.mp
          (hB_disj (Finset.mem_coe.mpr (Finset.mem_univ i))
            (Finset.mem_coe.mpr (Finset.mem_univ i')) hne.symm)
          hj (Finset.mem_filter.mp hi').2) id
      have hsum_eq : (fun ω : Ω ↦ ⟪Vn n ω, ξ⟫) =
          fun ω ↦ ∑ j ∈ Finset.univ.biUnion B, coeff j * Δ j ω := by
        ext ω
        have htele (q : Fin m) : renewalWalk Δ (kCurr n q) ω =
            ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i ≤ q), ∑ j ∈ B i, Δ j ω := by
          have hfin : ∀ r (hr : r ≤ m),
              ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < r), ∑ j ∈ B i, Δ j ω =
                if hr0 : r = 0 then 0 else renewalWalk Δ (kCurr n ⟨r - 1, by omega⟩) ω := by
            intro r; induction r with
            | zero => intro _; simp
            | succ r ih =>
              intro hr
              have h_ins : Finset.univ.filter (fun i : Fin m ↦ i.1 < r + 1) =
                  insert ⟨r, hr⟩ (Finset.univ.filter (fun i : Fin m ↦ i.1 < r)) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_insert, Fin.ext_iff]; omega
              rw [h_ins, Finset.sum_insert (by simp), ih (Nat.le_of_lt hr)]
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
              rcases eq_or_ne r 0 with rfl | hr0
              · simp only [↓reduceDIte, add_zero]
                have hk0 : kPrev n ⟨0, hr⟩ = 0 := by simp [kPrev]
                dsimp only [B]
                rw [hk0, Nat.Ico_zero_eq_range]; rfl
              · simp only [hr0, ↓reduceDIte]
                have h_eq_prev : kPrev n ⟨r, hr⟩ = kCurr n ⟨r - 1, by omega⟩ := by
                  simp [kPrev, kCurr, hr0]
                have h_le_prev : kCurr n ⟨r - 1, by omega⟩ ≤ kCurr n ⟨r, hr⟩ := by
                  rw [← h_eq_prev]; exact hkPrev_le n ⟨r, hr⟩
                dsimp only [B]
                rw [h_eq_prev, ← renewalWalk_sub_eq_sum_Ico Δ h_le_prev ω]
                have h_fin_eq : (⟨r + 1 - 1, by omega⟩ : Fin m) = ⟨r, hr⟩ := rfl
                rw [h_fin_eq]; ring
          have heq_filt : Finset.univ.filter (fun i : Fin m ↦ i ≤ q) =
              Finset.univ.filter (fun i : Fin m ↦ i.1 < q.1 + 1) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.le_def, Nat.lt_succ_iff]
          rw [heq_filt, hfin (q.1 + 1) q.isLt]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
          rfl
        rw [PiLp.inner_apply]
        dsimp only [Vn, PiLp.toLp_apply]
        simp_rw [RCLike.inner_apply, conj_trivial]
        have hlhs : (∑ q : Fin m, ξ q * (renewalWalk Δ (kCurr n q) ω / renewalQuantile μ n)) =
            ∑ i : Fin m, (η i / renewalQuantile μ n) * ∑ j ∈ B i, Δ j ω := by
          have h1 : (∑ q : Fin m, ξ q * (renewalWalk Δ (kCurr n q) ω / renewalQuantile μ n)) =
              ∑ q : Fin m, ∑ i : Fin m, if i ≤ q then
                ξ q * ((∑ j ∈ B i, Δ j ω) / renewalQuantile μ n) else 0 := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [htele q, Finset.sum_div, Finset.mul_sum, Finset.sum_filter]
          rw [h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [η]
          rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_filter,
            Finset.sum_div (s := Finset.univ)]
          refine Finset.sum_congr (M := ℝ) rfl fun q _ ↦ ?_
          split_ifs
          · exact (mul_div_assoc (ξ q) (∑ j ∈ B i, Δ j ω) (renewalQuantile μ n)).symm
          · simp
        rw [hlhs, Finset.sum_biUnion hB_disj]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [hcoeff_mem i hj]
      rw [hsum_eq]
      let W (j : ℕ) (ω : Ω) : ℝ := coeff j * Δ j ω
      have hW_indep : iIndepFun W P := hindep.comp (fun j x ↦ coeff j * x) (fun _ ↦ by fun_prop)
      have hW_meas (j : ℕ) : AEMeasurable (W j) P := ((hΔ_meas j).const_mul _).aemeasurable
      have hW_prod := congrFun
        ((hW_indep.restrict (Finset.univ.biUnion B)).charFun_map_fun_finsetSum_eq_prod
          (fun j _ ↦ hW_meas j)) 1
      rw [Finset.prod_apply] at hW_prod
      rw [hW_prod, Finset.prod_biUnion hB_disj]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have h1 : ∏ j ∈ B i, charFun (P.map (W j)) 1 =
          ∏ j ∈ B i, charFun (P.map (fun ω ↦ (η i / renewalQuantile μ n) * Δ j ω)) 1 :=
        Finset.prod_congr rfl fun j hj ↦ by congr 2; ext ω; simp [W, hcoeff_mem i hj]
      rw [h1]
      let W' (j : ℕ) (ω : Ω) : ℝ := (η i / renewalQuantile μ n) * Δ j ω
      have hW'_indep : iIndepFun W' P :=
        hindep.comp (fun _ x ↦ (η i / renewalQuantile μ n) * x) (fun _ ↦ by fun_prop)
      have hW'_meas (j : ℕ) : AEMeasurable (W' j) P := ((hΔ_meas j).const_mul _).aemeasurable
      have hW'_prod := congrFun
        ((hW'_indep.restrict (B i)).charFun_map_fun_finsetSum_eq_prod (fun j _ ↦ hW'_meas j)) 1
      rw [Finset.prod_apply] at hW'_prod
      rw [← hW'_prod]
      have h_law_sum : P.map (fun ω ↦ ∑ j ∈ B i, W' j ω) =
          P.map (fun ω ↦ η i *
            (renewalWalk Δ (kCurr n i - kPrev n i) ω / renewalQuantile μ n)) := by
        have hid_walk : IdentDistrib (fun ω ↦ ∑ j ∈ B i, Δ j ω)
            (renewalWalk Δ (kCurr n i - kPrev n i)) P P := by
          have h1 := hindep.hasLaw_finset_sum_convolutionPower hlaw (B i)
          have h2 := hindep.hasLaw_finset_sum_convolutionPower hlaw
            (Finset.range (kCurr n i - kPrev n i))
          have hcard : (B i).card = (Finset.range (kCurr n i - kPrev n i)).card := by
            simp [B, Nat.card_Ico, Finset.card_range]
          have hsum_b : (∑ j ∈ B i, Δ j) = fun ω ↦ ∑ j ∈ B i, Δ j ω := by ext ω; simp
          have hsum_eq2 : (∑ j ∈ Finset.range (kCurr n i - kPrev n i), Δ j) =
              renewalWalk Δ (kCurr n i - kPrev n i) := by ext ω; simp
          rw [hsum_b] at h1; rw [hsum_eq2] at h2
          exact ⟨h1.aemeasurable, h2.aemeasurable, h1.map_eq.trans (by rw [hcard, h2.map_eq])⟩
        have hcomp := hid_walk.comp (by fun_prop :
          Measurable fun x : ℝ ↦ η i * (x / renewalQuantile μ n))
        refine Eq.trans ?_ hcomp.map_eq
        congr 1; ext ω; dsimp only [W', Function.comp_apply]
        rw [← Finset.mul_sum]; ring
      rw [h_law_sum]
    rw [hY_charFun]
    have hprod_tend : Tendsto (fun n : ℕ ↦ ∏ i : Fin m, charFun (P.map (fun ω ↦
          η i * (renewalWalk Δ (kCurr n i - kPrev n i) ω / renewalQuantile μ n))) 1) atTop
        (𝓝 (∏ i : Fin m, charFun (P'.map (fun ω' ↦
          η i * (Real.Gamma (1 - α) ^ (1 / α) * (L (t' i) ω' - L (sPrev i) ω')))) 1)) :=
      tendsto_finsetProd (Finset.univ : Finset (Fin m)) fun i _ ↦ by
        have hk_lim : Tendsto (fun n : ℕ ↦ ((kCurr n i - kPrev n i : ℕ) : ℝ) / (n : ℝ)) atTop
            (𝓝 (t' i - sPrev i)) := by
          have h_floor (c : ℝ) (hc : 0 ≤ c) :
              Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) * c⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 c) := by
            have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
              (by simpa using tendsto_const_nhds.sub hinv)
              tendsto_const_nhds ?_ ?_
            · filter_upwards [eventually_ge_atTop 1] with n hn
              have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
              rw [le_div_iff₀ hn_pos, sub_mul, inv_mul_cancel₀ hn_pos.ne']
              linarith [Nat.lt_floor_add_one ((n : ℝ) * c)]
            · filter_upwards [eventually_ge_atTop 1] with n hn
              have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
              rw [div_le_iff₀ hn_pos]; linarith [Nat.floor_le (mul_nonneg hn_pos.le hc)]
          have h_curr := h_floor (t' i) (ht'_nn i)
          have h_prev : Tendsto (fun n : ℕ ↦ (kPrev n i : ℝ) / (n : ℝ)) atTop (𝓝 (sPrev i)) := by
            dsimp only [kPrev, sPrev]; split_ifs with hi0
            · simp
            · exact h_floor _ (ht'_nn _)
          have hsub := h_curr.sub h_prev
          refine hsub.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
          dsimp only [kCurr]; rw [← sub_div, ← Nat.cast_sub (hkPrev_le n i)]
        have h1d := tendstoInDistribution_renewalWalk_div_gamma_seq hindep hΔ_meas hlaw hht hα1 hL
          (sub_nonneg.mpr (hsPrev_le i)) hk_lim
        have h_id_sub : IdentDistrib (fun ω' ↦ Real.Gamma (1 - α) ^ (1 / α) * L (t' i - sPrev i) ω')
            (fun ω' ↦ Real.Gamma (1 - α) ^ (1 / α) * (L (t' i) ω' - L (sPrev i) ω')) P' P' := by
          have h0 : 0 ≤ sPrev i := by
            dsimp only [sPrev]; split_ifs
            · exact le_rfl
            · exact ht'_nn _
          exact (hL.isLevyProcess.identDistrib_sub h0 (hsPrev_le i)).symm.comp
            (by fun_prop : Measurable fun x : ℝ ↦ Real.Gamma (1 - α) ^ (1 / α) * x)
        have hchar := (h1d.continuous_comp (continuous_const.mul continuous_id :
          Continuous fun x : ℝ ↦ η i * x)).tendsto_charFun 1
        have hmap_eq := (h_id_sub.comp (by fun_prop : Measurable fun x : ℝ ↦ η i * x)).map_eq
        have hchar' : Tendsto (fun n ↦ charFun (P.map (fun ω ↦
            η i * (renewalWalk Δ (kCurr n i - kPrev n i) ω / renewalQuantile μ n))) 1) atTop
            (𝓝 (charFun (P'.map ((fun x : ℝ ↦ η i * x) ∘
              fun ω' ↦ Real.Gamma (1 - α) ^ (1 / α) * L (t' i - sPrev i) ω')) 1)) := by
          simpa [Function.comp_def] using hchar
        rwa [hmap_eq] at hchar'
    exact hprod_tend.congr fun n ↦ (hV_charFun n).symm
  have hpi := hLp.continuous_comp (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ))
  have hperm : Continuous (fun (v : Fin m → ℝ) (q : Fin m) ↦ v (σ.symm q)) :=
    continuous_pi fun q ↦ continuous_apply (σ.symm q)
  have hfin := hpi.continuous_comp hperm
  refine hfin.congr (fun n ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun ω' ↦ ?_)
  · ext q; simp [Vn, kCurr, t']
  · ext q; simp [Yvec, t']

private lemma hasHeavyTail_paretoMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    HasHeavyTail (paretoMeasure 1 α) α (fun _ ↦ 1) := by
  have := ProbabilityTheory.isProbabilityMeasure_paretoMeasure one_pos hα0
  refine ⟨this, ?_, hα0, hα1, isSlowlyVarying_const one_pos, fun {x} hx ↦ ?_⟩
  · rw [measure_eq_zero_iff_ae_notMem]
    exact (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α).mono fun y (hy : 1 ≤ y) ↦ by
      simp only [Set.mem_Iic, not_le]; linarith
  · have h_no_atom : (paretoMeasure 1 α) {x} = 0 := by
      rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal, withDensity_apply _
        (measurableSet_singleton x), Measure.restrict_eq_zero.mpr (Real.volume_singleton (a := x)),
        lintegral_zero_measure]
    have h_eq_ioi : (paretoMeasure 1 α).real (Set.Ici x) =
        (paretoMeasure 1 α).real (Set.Ioi x) := by
      rw [← Set.Ioi_union_left, measureReal_union (Set.disjoint_singleton_right.mpr
        Set.self_notMem_Ioi) (measurableSet_singleton x),
        show (paretoMeasure 1 α).real {x} = 0 by simp [measureReal_def, h_no_atom], add_zero]
    have h_cdf : (paretoMeasure 1 α).real (Set.Ioi x) = 1 - cdf (paretoMeasure 1 α) x := by
      rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, cdf_eq_real]
    rw [h_eq_ioi, h_cdf, TauCeti.Probability.cdf_paretoMeasure_eq one_pos hα0 x,
      ite_eq_right (not_lt.mpr hx), sub_sub_cancel, one_div, Real.inv_rpow (zero_le_one.trans hx),
      ← Real.rpow_neg (zero_le_one.trans hx), mul_one]

/-- Counterexample to unit-Laplace normalization without the Gamma factor:
under `1 / (1 - F(b_n)) = n`, for Pareto(`1/2`) innovations on `[1, ∞)`, `T_n / b_n` does NOT
converge in distribution to the unit-Laplace `1/2`-stable subordinator `L₁`; its true limit is
`Γ(1/2)² L₁ = π L₁` (`E[exp(-L₁)] = e⁻¹ ≠ e^{-√π}`). -/
theorem not_tendstoInDistribution_pareto_half_unit_laplace :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Δ : ℕ → Ω → ℝ),
      iIndepFun Δ P ∧ (∀ j, Measurable (Δ j)) ∧
        (∀ j, HasLaw (Δ j) (paretoMeasure 1 (1 / 2)) P) ∧
        ¬ TendstoInDistribution
            (fun n ω ↦ renewalWalk Δ n ω / renewalQuantile (paretoMeasure 1 (1 / 2)) n)
            atTop (fun ω' ↦ stableSubordinator (1 / 2) 1 ω')
            (fun _ ↦ P) (stableSubordinatorProb (1 / 2)) := by
  let μ := paretoMeasure 1 (1 / 2 : ℝ)
  have := ProbabilityTheory.isProbabilityMeasure_paretoMeasure
    one_pos (by norm_num : (0 : ℝ) < 1 / 2)
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let Δ : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hP : IsProbabilityMeasure P := inferInstance
  have hΔ_meas : ∀ j, Measurable (Δ j) := fun j ↦ measurable_pi_apply j
  have hindep : iIndepFun Δ P :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ ↦ (id : ℝ → ℝ))
      (fun _ ↦ measurable_id)
  have hlaw : ∀ j, HasLaw (Δ j) μ P := fun j ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) j).hasLaw
  refine ⟨ℕ → ℝ, inferInstance, P, hP, Δ, hindep, hΔ_meas, hlaw, fun hbad ↦ ?_⟩
  have hht := hasHeavyTail_paretoMeasure (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hL := isUnitAlphaStableSubordinator_stableSubordinator (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have htrue := tendstoInDistribution_renewalWalk_div_gamma hindep hΔ_meas hlaw hht (by norm_num) hL
  have h_law_eq : (stableSubordinatorProb (1 / 2)).map
      (fun ω' ↦ Real.Gamma (1 - 1 / 2) ^ (1 / (1 / 2 : ℝ)) * stableSubordinator (1 / 2) 1 ω') =
      (stableSubordinatorProb (1 / 2)).map (stableSubordinator (1 / 2) 1) := by
    have ht1 := htrue.tendsto; have ht2 := hbad.tendsto
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique ht1 ht2)
  have h_lap_eq :
      ∫ ω', Real.exp (-1 * (Real.Gamma (1 - 1 / 2) ^ (1 / (1 / 2 : ℝ)) *
        stableSubordinator (1 / 2) 1 ω')) ∂(stableSubordinatorProb (1 / 2)) =
      ∫ ω', Real.exp (-1 * stableSubordinator (1 / 2) 1 ω') ∂(stableSubordinatorProb (1 / 2)) := by
    have hm1 : Measurable (fun ω' ↦
        Real.Gamma (1 - 1 / 2) ^ (1 / (1 / 2 : ℝ)) * stableSubordinator (1 / 2) 1 ω') :=
      (hL.measurable_eval zero_le_one).const_mul _
    have hm2 : Measurable (stableSubordinator (1 / 2) 1) := hL.measurable_eval zero_le_one
    calc ∫ ω', Real.exp (-1 * (Real.Gamma (1 - 1 / 2) ^ (1 / (1 / 2 : ℝ)) *
          stableSubordinator (1 / 2) 1 ω')) ∂(stableSubordinatorProb (1 / 2))
        = ∫ x, Real.exp (-1 * x) ∂((stableSubordinatorProb (1 / 2)).map (fun ω' ↦
            Real.Gamma (1 - 1 / 2) ^ (1 / (1 / 2 : ℝ)) * stableSubordinator (1 / 2) 1 ω')) :=
          (integral_map hm1.aemeasurable
        ((continuous_const.mul continuous_id).rexp.measurable.aestronglyMeasurable)).symm
      _ = ∫ x, Real.exp (-1 * x) ∂((stableSubordinatorProb (1 / 2)).map
            (stableSubordinator (1 / 2) 1)) := by rw [h_law_eq]
      _ = ∫ ω', Real.exp (-1 * stableSubordinator (1 / 2) 1 ω')
            ∂(stableSubordinatorProb (1 / 2)) := integral_map hm2.aemeasurable
              ((continuous_const.mul continuous_id).rexp.measurable.aestronglyMeasurable)
  have h_lhs :
      ∫ ω', Real.exp (-1 * (Real.Gamma (1 - 1 / 2) ^ (1 / (1 / 2 : ℝ)) *
        stableSubordinator (1 / 2) 1 ω')) ∂(stableSubordinatorProb (1 / 2)) =
      Real.exp (-Real.sqrt Real.pi) := by
    have hΓ : Real.Gamma (1 - 1 / 2 : ℝ) = Real.sqrt Real.pi := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]; exact Real.Gamma_one_half_eq
    have heq : (fun ω' ↦ Real.exp (-1 * (Real.Gamma (1 - 1 / 2) ^ (1 / (1 / 2 : ℝ)) *
        stableSubordinator (1 / 2) 1 ω'))) =
        fun ω' ↦ Real.exp (-(Real.pi : ℝ) * stableSubordinator (1 / 2) 1 ω') := by
      ext ω'; rw [hΓ, show (1 / (1 / 2 : ℝ)) = (2 : ℝ) by norm_num, Real.rpow_two,
        Real.sq_sqrt Real.pi_pos.le]; ring_nf
    rw [heq, hL.laplace zero_le_one Real.pi_pos.le, neg_one_mul, Real.sqrt_eq_rpow]
  have h_rhs :
      ∫ ω', Real.exp (-1 * stableSubordinator (1 / 2) 1 ω') ∂(stableSubordinatorProb (1 / 2)) =
      Real.exp (-1) := by
    have heq : (fun ω' ↦ Real.exp (-1 * stableSubordinator (1 / 2) 1 ω')) =
        fun ω' ↦ Real.exp (-(1 : ℝ) * stableSubordinator (1 / 2) 1 ω') := by ext; ring_nf
    rw [heq, hL.laplace zero_le_one zero_le_one, neg_one_mul, Real.one_rpow]
  rw [h_lhs, h_rhs] at h_lap_eq
  have hsqrt_eq := neg_inj.mp (Real.exp_injective h_lap_eq)
  have hpi1 : Real.pi = 1 := by
    calc Real.pi = Real.sqrt Real.pi ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
      _ = 1 ^ 2 := by rw [hsqrt_eq]
      _ = 1 := by norm_num
  linarith [Real.two_le_pi]

end LaplaceAndLimitLaws

/-! ### Full Functional CLT in Skorokhod Space `SkorokhodD01` (`\label{fclt}`) -/

section FunctionalCLT

open scoped unitInterval

/-- Sample-path restriction of a unit-Laplace `α`-stable subordinator `L` to `[0, 1]` as an
element of `SkorokhodD01`. -/
def IsUnitAlphaStableSubordinator.pathD01
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {L : ℝ → Ω' → ℝ} {α : ℝ}
    (hL : IsUnitAlphaStableSubordinator P' L α) (ω' : Ω') : SkorokhodD01 :=
  ⟨fun t : I ↦ L (t : ℝ) ω', by
    let hcad := hL.isLevyProcess.isCadlag ω'
    let φ : I → ℝ≥0 := fun s ↦ ⟨(s : ℝ), s.2.1⟩
    have hφ_cont : Continuous φ := continuous_subtype_val.subtype_mk _
    refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · exact (hcad.isRightContinuous (φ t)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun _ hs ↦ hs))
    · obtain ⟨l, hl⟩ := hcad.tendsto_nhdsLT (φ t)
      exact ⟨l, hl.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun _ hs ↦ hs))⟩⟩

@[simp, grind =]
theorem IsUnitAlphaStableSubordinator.pathD01_apply
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {L : ℝ → Ω' → ℝ} {α : ℝ}
    (hL : IsUnitAlphaStableSubordinator P' L α) (ω' : Ω') (t : I) :
    hL.pathD01 ω' t = L (t : ℝ) ω' := rfl

theorem IsUnitAlphaStableSubordinator.measurable_pathD01
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {L : ℝ → Ω' → ℝ} {α : ℝ}
    (hL : IsUnitAlphaStableSubordinator P' L α) :
    Measurable hL.pathD01 := by
  rw [measurable_iff_le_map, show SkorokhodD01.instMeasurableSpace =
    SkorokhodD01.cylindricalMeasurableSpace from
      SkorokhodD01.instMeasurableSpace_eq_cylindricalMeasurableSpace,
    SkorokhodD01.cylindricalMeasurableSpace_def]
  refine iSup_le fun t ↦ ?_
  rw [← measurable_iff_le_map, measurable_iff_comap_le, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (hL.measurable_eval t.2.1)

private lemma tendsto_natCast_mul_measureReal_Ioi_mul_renewalQuantile
    {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ} (hht : HasHeavyTail μ α ℓ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * μ.real (Set.Ioi (a * renewalQuantile μ n)))
      atTop (𝓝 (a ^ (-α))) := by
  have := hht.isProbabilityMeasure
  have hb_top := hht.tendsto_renewalQuantile_atTop
  have hab_top : Tendsto (fun n : ℕ ↦ a * renewalQuantile μ n) atTop atTop :=
    hb_top.const_mul_atTop ha
  have h_equiv : Tendsto (fun x : ℝ ↦ μ.real (Set.Ioi x) / (x ^ (-α) * ℓ x)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one
      ((eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦
        (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _)
          (hht.slowlyVarying_pos hx)).ne')).mp hht.isEquivalent_measureReal_Ioi
  have hA := h_equiv.comp hab_top
  have hB := (hht.isSlowlyVarying_tailFactor.tendsto_div ha).comp hb_top
  have hprod :=
    ((hA.mul hB).mul hht.tendsto_natCast_mul_rpow_neg_mul_ell_renewalQuantile).mul
      (tendsto_const_nhds (x := a ^ (-α)))
  rw [one_mul, one_mul, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hb_top.eventually (eventually_ge_atTop (1 : ℝ)),
    hab_top.eventually (eventually_ge_atTop (1 : ℝ))] with n _ hbn1 hab1
  have hbn_pos : 0 < renewalQuantile μ n := zero_lt_one.trans_le hbn1
  have hℓb_ne : ℓ (renewalQuantile μ n) ≠ 0 := (hht.slowlyVarying_pos hbn1).ne'
  have hℓab_ne : ℓ (a * renewalQuantile μ n) ≠ 0 := (hht.slowlyVarying_pos hab1).ne'
  have ha_pow : a ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have hbn_pow : renewalQuantile μ n ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos hbn_pos _).ne'
  dsimp only [Function.comp_apply]
  rw [← hht.eq_tailFactor_of_one_le hab1, ← hht.eq_tailFactor_of_one_le hbn1,
    Real.mul_rpow ha.le hbn_pos.le]
  field_simp [ha_pow, hbn_pow, hℓb_ne, hℓab_ne]

private lemma endpointTight_renewalWalk_shifted
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℕ → Ω → ℝ}
    {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (hindep : iIndepFun Δ P) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hlaw : ∀ j, HasLaw (Δ j) μ P) (hht : HasHeavyTail μ α ℓ) (hα1 : α < 1)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {L : ℝ → Ω' → ℝ} (hL : IsUnitAlphaStableSubordinator P' L α) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 ≤ M ∧
      ∀ n, P {ω | M < ∑ j ∈ Finset.range (n + 2), (Δ j ω / renewalQuantile μ (n + 2))} ≤ η := by
  have h1d := tendstoInDistribution_renewalWalk_div_gamma hindep hΔ_meas hlaw hht hα1 hL
  have htight_end := TauCeti.isTightMeasureSet_range_of_tendsto h1d.tendsto
  intro η hη
  obtain ⟨K, hKc, hKη⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    htight_end η hη
  have hM_sub : ∃ M : ℝ, 0 ≤ M ∧ Set.Ioi M ⊆ Kᶜ := by
    rcases K.eq_empty_or_nonempty with rfl | _
    · exact ⟨0, le_rfl, (Set.subset_univ _).trans_eq Set.compl_empty.symm⟩
    · obtain ⟨b, hb⟩ := hKc.bddAbove
      exact ⟨max 0 b, le_max_left _ _, fun x hx hxK ↦
        not_lt_of_ge ((hb hxK).trans (le_max_right 0 b)) hx⟩
  obtain ⟨M, hM0, hMIoi⟩ := hM_sub
  refine ⟨M, hM0, fun n ↦ ?_⟩
  have hmeas : Measurable (fun ω ↦ renewalWalk Δ (n + 2) ω / renewalQuantile μ (n + 2)) :=
    (measurable_renewalWalk hΔ_meas _).div_const _
  have hpre : {ω | M < ∑ j ∈ Finset.range (n + 2), (Δ j ω / renewalQuantile μ (n + 2))} =
      (fun ω ↦ renewalWalk Δ (n + 2) ω / renewalQuantile μ (n + 2)) ⁻¹' Set.Ioi M := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, renewalWalk_apply,
      Finset.sum_div]
  rw [hpre, ← Measure.map_apply hmeas measurableSet_Ioi]
  exact (measure_mono hMIoi).trans (hKη _ ⟨n + 2, rfl⟩)

private lemma smallJump_lintegral_renewalWalk_shifted
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℕ → Ω → ℝ}
    {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ} (hΔ_meas : ∀ j, Measurable (Δ j))
    (hlaw : ∀ j, HasLaw (Δ j) μ P) (hht : HasHeavyTail μ α ℓ) (hα1 : α < 1) :
    ∀ r > 0, ∃ a > 0, ∀ n,
      (∫⁻ ω, ∑ j ∈ Finset.range (n + 2),
        ENNReal.ofReal (if Δ j ω / renewalQuantile μ (n + 2) ≤ a
          then Δ j ω / renewalQuantile μ (n + 2) else 0) ∂P) ≤ ENNReal.ofReal r := by
  have := hht.isProbabilityMeasure
  intro r hr
  have h1mα : 0 < 1 - α := sub_pos.mpr hα1
  let a₀ : ℝ := (r * (1 - α) / 2) ^ (1 / (1 - α))
  have ha₀ : 0 < a₀ := Real.rpow_pos_of_pos (by positivity) _
  have ha₀_eq : (2 / (1 - α)) * a₀ ^ (1 - α) = r := by
    dsimp only [a₀]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1mα.ne', Real.rpow_one]
    field_simp [h1mα.ne']
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (hht.eventually_lintegral_div_renewalQuantile_indicator_le hα1 ha₀)
  let D : ℝ := max (N₁ : ℝ) 1
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let a : ℝ := min a₀ (r / D)
  refine ⟨a, lt_min ha₀ (div_pos hr hD_pos), fun n ↦ ?_⟩
  let k : ℕ := n + 2
  let g (j : ℕ) (ω : Ω) : ℝ≥0∞ :=
    ENNReal.ofReal (if Δ j ω / renewalQuantile μ k ≤ a then Δ j ω / renewalQuantile μ k else 0)
  have hg_meas (j : ℕ) : Measurable (g j) :=
    ENNReal.measurable_ofReal.comp (Measurable.ite (((hΔ_meas j).div_const _) measurableSet_Iic)
      ((hΔ_meas j).div_const _) measurable_const)
  change (∫⁻ ω, ∑ j ∈ Finset.range k, g j ω ∂P) ≤ ENNReal.ofReal r
  rw [lintegral_finsetSum (Finset.range k) fun j _ ↦ hg_meas j]
  by_cases hk : N₁ ≤ k
  · have hk_pos : (0 : ℝ) < k := by positivity
    have h_each (j : ℕ) : ∫⁻ ω, g j ω ∂P ≤ ENNReal.ofReal (r / (k : ℝ)) := by
      let h_fn : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
        (if x / renewalQuantile μ k ≤ a₀ then max (x / renewalQuantile μ k) 0 else 0)
      have hh_meas : Measurable h_fn :=
        ENNReal.measurable_ofReal.comp (Measurable.ite ((measurable_id.div_const _)
          measurableSet_Iic) ((measurable_id.div_const _).max measurable_const) measurable_const)
      have hpt : ∀ ω, g j ω ≤ h_fn (Δ j ω) := fun ω ↦ by
        dsimp only [g, h_fn, k]; split_ifs with h1 h2 h2
        · exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
        · exact absurd (h1.trans (min_le_left _ _)) h2
        · exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
        · exact le_rfl
      calc ∫⁻ ω, g j ω ∂P ≤ ∫⁻ ω, h_fn (Δ j ω) ∂P := lintegral_mono hpt
        _ = ∫⁻ x, h_fn x ∂(P.map (Δ j)) := (lintegral_map hh_meas (hΔ_meas j)).symm
        _ = ∫⁻ x, h_fn x ∂μ := by rw [(hlaw j).map_eq]
        _ ≤ ENNReal.ofReal ((2 / (1 - α)) * a₀ ^ (1 - α) / (k : ℝ)) := hN₁ k hk
        _ = ENNReal.ofReal (r / (k : ℝ)) := by rw [ha₀_eq]
    calc ∑ j ∈ Finset.range k, ∫⁻ ω, g j ω ∂P
        ≤ ∑ _ ∈ Finset.range k, ENNReal.ofReal (r / (k : ℝ)) := Finset.sum_le_sum fun j _ ↦ h_each j
      _ = (k : ℝ≥0∞) * ENNReal.ofReal (r / (k : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ENNReal.ofReal ((k : ℝ) * (r / (k : ℝ))) := by
          rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul hk_pos.le]
      _ = ENNReal.ofReal r := by rw [mul_div_cancel₀ r hk_pos.ne']
  · push Not at hk
    have h_each (j : ℕ) : ∫⁻ ω, g j ω ∂P ≤ ENNReal.ofReal (r / D) := by
      have hpt : ∀ ω, g j ω ≤ ENNReal.ofReal (r / D) := fun ω ↦ by
        dsimp only [g]; refine ENNReal.ofReal_le_ofReal ?_
        split_ifs with h1
        · exact h1.trans (min_le_right _ _)
        · exact (div_pos hr hD_pos).le
      calc ∫⁻ ω, g j ω ∂P ≤ ∫⁻ _ : Ω, ENNReal.ofReal (r / D) ∂P := lintegral_mono hpt
        _ = ENNReal.ofReal (r / D) := by rw [lintegral_const, measure_univ, mul_one]
    calc ∑ j ∈ Finset.range k, ∫⁻ ω, g j ω ∂P
        ≤ ∑ _ ∈ Finset.range k, ENNReal.ofReal (r / D) := Finset.sum_le_sum fun j _ ↦ h_each j
      _ = (k : ℝ≥0∞) * ENNReal.ofReal (r / D) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ENNReal.ofReal ((k : ℝ) * (r / D)) := by
          rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal (by
          have hk_le_D : (k : ℝ) ≤ D := (Nat.cast_le.mpr hk.le).trans (le_max_left _ _)
          rw [mul_div_assoc', div_le_iff₀ hD_pos, mul_comm r D]
          exact mul_le_mul_of_nonneg_right hk_le_D hr.le)

private lemma largeJump_measure_renewalWalk_shifted
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Δ : ℕ → Ω → ℝ}
    {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ} (hΔ_meas : ∀ j, Measurable (Δ j))
    (hlaw : ∀ j, HasLaw (Δ j) μ P) (hht : HasHeavyTail μ α ℓ) :
    ∀ a > 0, ∃ C : ℝ≥0, ∀ n j, j < n + 2 →
      P {ω | a < Δ j ω / renewalQuantile μ (n + 2)} ≤ (C : ℝ≥0∞) / ((n + 2 : ℕ) : ℝ≥0∞) := by
  have := hht.isProbabilityMeasure
  intro a ha
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((tendsto_natCast_mul_measureReal_Ioi_mul_renewalQuantile hht ha).eventually
      (gt_mem_nhds (lt_add_one (a ^ (-α)))))
  let C : ℝ≥0 := ⟨max (a ^ (-α) + 1) (N₁ : ℝ), le_trans (Nat.cast_nonneg N₁) (le_max_right _ _)⟩
  refine ⟨C, fun n j _ ↦ ?_⟩
  let k : ℕ := n + 2
  have hk_pos : (0 : ℝ) < k := by positivity
  have hbn_pos : 0 < renewalQuantile μ k := hht.renewalQuantile_pos (by omega)
  have hpre : {ω | a < Δ j ω / renewalQuantile μ k} =
      (Δ j) ⁻¹' Set.Ioi (a * renewalQuantile μ k) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, k, lt_div_iff₀ hbn_pos]
  rw [hpre, ← Measure.map_apply (hΔ_meas j) measurableSet_Ioi, (hlaw j).map_eq]
  have hk_bd : (k : ℝ) * μ.real (Set.Ioi (a * renewalQuantile μ k)) ≤ (C : ℝ) := by
    by_cases hk : N₁ ≤ k
    · exact (hN₁ k hk).le.trans (le_max_left _ _)
    · push Not at hk
      exact (mul_le_of_le_one_right (Nat.cast_nonneg k) measureReal_le_one).trans
        ((Nat.cast_le.mpr hk.le).trans (le_max_right _ _))
  calc μ (Set.Ioi (a * renewalQuantile μ k))
      = ENNReal.ofReal (μ.real (Set.Ioi (a * renewalQuantile μ k))) :=
        (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    _ ≤ ENNReal.ofReal ((C : ℝ) / (k : ℝ)) :=
        ENNReal.ofReal_le_ofReal ((le_div_iff₀ hk_pos).mpr (by rw [mul_comm]; exact hk_bd))
    _ = ENNReal.ofReal (C : ℝ) / ENNReal.ofReal (k : ℝ) := ENNReal.ofReal_div_of_pos hk_pos
    _ = (C : ℝ≥0∞) / ((k : ℕ) : ℝ≥0∞) := by
        rw [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]

private lemma isTight_flatRightInterpD01_renewalWalk_shifted
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℕ → Ω → ℝ}
    {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (hindep : iIndepFun Δ P) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hlaw : ∀ j, HasLaw (Δ j) μ P) (hht : HasHeavyTail μ α ℓ) (hα1 : α < 1)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {L : ℝ → Ω' → ℝ} (hL : IsUnitAlphaStableSubordinator P' L α) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦ P.map (fun ω ↦
      flatRightInterpD01 (fun k ↦ renewalWalk Δ k ω / renewalQuantile μ (n + 2)) (n + 2))) := by
  let X (n j : ℕ) (ω : Ω) : ℝ := Δ j ω / renewalQuantile μ (n + 2)
  have hΔ_nn (j : ℕ) : ∀ᵐ ω ∂P, 0 ≤ Δ j ω := by
    have := (hlaw j).map_eq ▸ hht.measure_Iic_zero
    rw [Measure.map_apply (hΔ_meas j) measurableSet_Iic, measure_eq_zero_iff_ae_notMem] at this
    exact this.mono fun _ hω ↦ (not_le.mp hω).le
  have htight_raw := isTightMeasureSet_flatRightInterpD01_of_nonneg_indep
    (Ω := fun _ : ℕ ↦ Ω) (P := fun _ : ℕ ↦ P) (m := fun n ↦ n + 2) (tendsto_add_atTop_nat 2)
    (X := X) (fun n j _ ↦ (hΔ_meas j).div_const _)
    (fun n j _ ↦ (hΔ_nn j).mono fun ω hω ↦ div_nonneg hω (hht.renewalQuantile_pos (by omega)).le)
    (fun n ↦ hindep.comp (fun _ x ↦ x / renewalQuantile μ (n + 2)) (fun _ ↦ by fun_prop))
    (endpointTight_renewalWalk_shifted hindep hΔ_meas hlaw hht hα1 hL)
    (smallJump_lintegral_renewalWalk_shifted hΔ_meas hlaw hht hα1)
    (largeJump_measure_renewalWalk_shifted hΔ_meas hlaw hht)
  have hfun (n : ℕ) : (fun ω ↦ flatRightInterpD01 (fun k ↦ ∑ j ∈ Finset.range k, X n j ω)
      (n + 2)) =
      fun ω ↦ flatRightInterpD01 (fun k ↦ renewalWalk Δ k ω / renewalQuantile μ (n + 2))
        (n + 2) := by
    ext ω t; simp only [flatRightInterpD01_apply, X, renewalWalk_apply, Finset.sum_div]
  simp_rw [hfun] at htight_raw
  exact htight_raw

/-- **Full functional central limit theorem in `SkorokhodD01` (`\label{fclt}`)** for heavy-tailed
renewal walks when `0 < α < 1`:
`(t ↦ T_{⌊nt⌋} / b_n) →^d Γ(1 - α)^{1/α} • L` in `SkorokhodD01`. -/
theorem tendstoInDistribution_flatRightInterpD01_renewalWalk
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℕ → Ω → ℝ}
    {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (hindep : iIndepFun Δ P) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hlaw : ∀ j, HasLaw (Δ j) μ P) (hht : HasHeavyTail μ α ℓ) (hα1 : α < 1)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {L : ℝ → Ω' → ℝ} (hL : IsUnitAlphaStableSubordinator P' L α) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ flatRightInterpD01 (fun k ↦ renewalWalk Δ k ω / renewalQuantile μ n) n)
      atTop (fun ω' ↦ Real.Gamma (1 - α) ^ (1 / α) • hL.pathD01 ω') (fun _ ↦ P) P' := by
  let W (n : ℕ) (ω : Ω) : SkorokhodD01 :=
    flatRightInterpD01 (fun k ↦ renewalWalk Δ k ω / renewalQuantile μ n) n
  let Y (ω' : Ω') : SkorokhodD01 := Real.Gamma (1 - α) ^ (1 / α) • hL.pathD01 ω'
  let W' (n : ℕ) (ω : Ω) : SkorokhodD01 := W (n + 2) ω
  have hW_meas (n : ℕ) : Measurable (W n) :=
    measurable_flatRightInterpD01 fun k _ ↦ (measurable_renewalWalk hΔ_meas k).div_const _
  have hY_meas : Measurable Y := by
    rw [measurable_iff_le_map, show SkorokhodD01.instMeasurableSpace =
      SkorokhodD01.cylindricalMeasurableSpace from
        SkorokhodD01.instMeasurableSpace_eq_cylindricalMeasurableSpace,
      SkorokhodD01.cylindricalMeasurableSpace_def]
    refine iSup_le fun t ↦ ?_
    rw [← measurable_iff_le_map, measurable_iff_comap_le, MeasurableSpace.comap_comp]
    exact measurable_iff_comap_le.mp ((hL.measurable_eval t.2.1).const_mul _)
  have hTight := isTight_flatRightInterpD01_renewalWalk_shifted hindep hΔ_meas hlaw hht hα1 hL
  have hfidi : ∀ (k : ℕ) (t : Fin k → I),
      TendstoInDistribution (fun n ω i ↦ W' n ω (t i)) atTop (fun ω' i ↦ Y ω' (t i))
        (fun _ ↦ P) P' := fun k t ↦ by
    have hf := tendstoInDistribution_renewalWalk_fidi hindep hΔ_meas hlaw hht hα1 hL
      (fun i ↦ (t i : ℝ)) fun i ↦ (t i).2.1
    refine ⟨fun n ↦ Measurable.aemeasurable (Measurable.of_eval fun i ↦
        (SkorokhodD01.measurable_eval (t i)).comp (hW_meas (n + 2))),
      Measurable.aemeasurable (Measurable.of_eval fun i ↦
        (SkorokhodD01.measurable_eval (t i)).comp hY_meas), ?_⟩
    have h_seq : (fun n : ℕ ↦ (⟨P.map (fun ω i ↦ W' n ω (t i)), inferInstance⟩ :
        ProbabilityMeasure (Fin k → ℝ))) =
        (fun n : ℕ ↦ ⟨P.map (fun ω i ↦ renewalWalk Δ ⌊(n : ℝ) * (t i : ℝ)⌋₊ ω /
          renewalQuantile μ n), inferInstance⟩) ∘ (fun n : ℕ ↦ n + 2) := by
      ext1 n; exact ProbabilityMeasure.toMeasure_injective rfl
    have h_lim : (⟨P'.map (fun ω' i ↦ Y ω' (t i)), inferInstance⟩ :
        ProbabilityMeasure (Fin k → ℝ)) =
        ⟨P'.map (fun ω' i ↦ Real.Gamma (1 - α) ^ (1 / α) * L (t i : ℝ) ω'), inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective rfl
    rw [h_seq, h_lim]
    exact hf.tendsto.comp (tendsto_add_atTop_nat 2)
  have h_shift := tendstoInDistribution_skorokhodD01_of_isTightMeasureSet_of_fidi
    (fun n ↦ (hW_meas (n + 2)).aemeasurable) hY_meas.aemeasurable hTight hfidi
  exact ⟨fun n ↦ (hW_meas n).aemeasurable, hY_meas.aemeasurable,
    (tendsto_add_atTop_iff_nat 2).mp h_shift.tendsto⟩

end FunctionalCLT

end Papers.arxiv_2409_09498

end

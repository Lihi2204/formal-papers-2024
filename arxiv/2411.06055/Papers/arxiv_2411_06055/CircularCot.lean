module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinran Liu, Yikun Bai, Rocío Díaz Martín,
   Kaiwen Shi, Ashkan Shahbazi, Bennett A. Landman, Catie Chang, Soheil Kolouri, "Linear
   Spherical Sliced Optimal Transport: A Fast Metric for Comparing Spherical Data",
   arXiv:2411.06055 (v1), https://arxiv.org/abs/2411.06055. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2411_06055.Defs
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
import TauCeti.Probability.Distributions.Uniform.AddCircle

/-!
# Circular Optimal Transport Equivalence, `COT_p` Metricity, and Uniform-Reference Bridge

This module formalizes Section 2.1 (`eq:cot2`, `arXiv:2411.06055v1`, lines 166–219) of Xinran Liu,
Yikun Bai, Rocío Díaz Martín, Kaiwen Shi, Ashkan Shahbazi, Bennett A. Landman, Catie Chang, and
Soheil Kolouri, *"Linear Spherical Sliced Optimal Transport: A Fast Metric for Comparing Spherical
Data"* (`arXiv:2411.06055v1`), proved under standard Lean axioms:

1. **COT Coupling/Quantile-Shift Equivalence (`eq:cot2`)**: For any Borel probability measures `μ`
   and `ν` on `𝕊¹` and any nonnegative convex nondecreasing function `h` on `[0, ∞)`,
   `cotCouplingCost h μ ν = cotShiftCost h μ ν` (`cotCouplingCost_eq_cotShiftCost`, together with
   the global-domain variant `cotCouplingCost_eq_cotShiftCost_of_convexOn_univ`).
2. **Metricity of `COT_p^{1/p}` (`1 ≤ p < ∞`)**: Identification of `cotDist p μ ν ^ p` with both
   `cotCouplingCost (fun t ↦ |t| ^ p) μ ν` and `cotShiftCost (fun t ↦ |t| ^ p) μ ν`, metric
   axioms on Borel probability measures over `𝕊¹`, and the metric space carrier
   `CircularCOTSpace p hp`.
3. **Quadratic Uniform-Reference `COT_2` Minimizer and `LCOT_2` Bridge**: Evaluation of the
   uniform quantile `circularQuantile` on `𝕊¹`, attainment of `cotShiftCost` and
   `cotCouplingCost` at the antipodal shift `circularMean ν - 1 / 2`, and the exact identity
   `cotDist 2 μ₀ ν = lcot2 μ₀ ν` for `μ₀ = Unif(𝕊¹)`.
-/

public section

namespace Papers.arxiv_2411_06055

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace ENNReal Topology

/-! ## 1. Coupling and Quantile-Shift Equivalence (`eq:cot2`) -/

private theorem restrict_Ioc_eq_Ioo (a b : ℝ) :
    Measure.restrict (volume : Measure ℝ) (Set.Ioc a b) =
      Measure.restrict volume (Set.Ioo a b) := by
  refine Measure.restrict_congr_set <| ae_iff.mpr <|
    measure_mono_null (t := {b}) (fun x hx ↦ ?_) Real.volume_singleton
  have hx' : ¬ (x ∈ Set.Ioc a b ↔ x ∈ Set.Ioo a b) := hx
  rw [Set.mem_Ioc, Set.mem_Ioo] at hx'
  exact Set.mem_singleton_iff.mpr <| by_contra fun hne ↦
    hx' ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, lt_of_le_of_ne h1 hne⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, h1.le⟩⟩

private theorem measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private theorem continuousOn_Ici_of_convexOn_monotoneOn {h : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ici 0) h) (hmono : MonotoneOn h (Set.Ici 0)) :
    ContinuousOn h (Set.Ici 0) := fun x hx ↦ by
  rcases hx.eq_or_lt with rfl | hxpos
  · have htop : Filter.Tendsto (fun t : ℝ ↦ h 0 + t * (h 1 - h 0))
        (𝓝[Set.Ici 0] 0) (𝓝 (h 0)) := by
      simpa using ((continuous_const.tendsto (0 : ℝ)).add
        ((continuous_id.tendsto 0).mul_const (h 1 - h 0))).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
    · have hIco : Set.Ico (0 : ℝ) 1 ∈ 𝓝[Set.Ici 0] 0 := by
        rw [show Set.Ico (0 : ℝ) 1 = Set.Ici 0 ∩ Set.Iio 1 by ext; simp]
        exact inter_mem_nhdsWithin _ (Iio_mem_nhds zero_lt_one)
      filter_upwards [hIco] with t ht
      have hle := hconv.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
        (show (1 : ℝ) ∈ Set.Ici 0 by norm_num) (sub_nonneg.mpr ht.2.le) ht.1 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hle; linarith
  · exact ((by simpa [interior_Ici] using hconv.continuousOn_interior :
      ContinuousOn h (Set.Ioi 0)).continuousAt (isOpen_Ioi.mem_nhds hxpos)).continuousWithinAt

private theorem continuous_comp_max_zero {h : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ici 0) h) (hmono : MonotoneOn h (Set.Ici 0)) :
    Continuous (fun t : ℝ ↦ h (max t 0)) :=
  (continuousOn_Ici_of_convexOn_monotoneOn hconv hmono).comp_continuous
    (continuous_id.max continuous_const) fun t ↦ le_max_right t 0

private theorem measurable_comp_of_convexOn_monotoneOn {α : Type*} [MeasurableSpace α]
    {h : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ici 0) h) (hmono : MonotoneOn h (Set.Ici 0))
    {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) :
    Measurable fun x ↦ h (f x) := by
  have heq : (fun x ↦ h (f x)) = fun x ↦ h (max (f x) 0) :=
    funext fun x ↦ by rw [max_eq_left (hf0 x)]
  rw [heq]; exact (continuous_comp_max_zero hconv hmono).measurable.comp hf

private theorem dist_coe_unitAddCircle_le_abs (a b : ℝ) :
    dist (a : UnitAddCircle) (b : UnitAddCircle) ≤ |a - b| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
  simpa using round_le (a - b) 0

private theorem map_coe_unitAddCircle_restrict_Ioo :
    (Measure.restrict volume (Set.Ioo (0 : ℝ) 1)).map ((↑) : ℝ → UnitAddCircle) =
      (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  have hunif : TauCeti.Probability.uniformMeasure (0 : ℝ) (0 + 1) =
      Measure.restrict volume (Set.Ioo (0 : ℝ) 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul, zero_add,
      show (ENNReal.ofReal ((1 : ℝ) - 0))⁻¹ = 1 by simp, one_smul, restrict_Ioc_eq_Ioo]
  rw [← hunif]; exact TauCeti.Probability.map_coe_uniformMeasure (T := (1 : ℝ)) 0

private theorem map_unitCircleHomeomorph_circularQuantile_shift
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν]
    (α : ℝ) :
    (Measure.restrict volume (Set.Ioo (0 : ℝ) 1)).map
        (fun t : ℝ ↦ unitCircleHomeomorph (circularQuantile ν (t - α) : UnitAddCircle)) =
      ν := by
  let μI : Measure ℝ := Measure.restrict volume (Set.Ioo (0 : ℝ) 1)
  let hmk : Measurable ((↑) : ℝ → UnitAddCircle) :=
    (AddCircle.continuous_mk' (1 : ℝ)).measurable
  let F : UnitAddCircle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun θ ↦
    unitCircleHomeomorph (circularQuantile ν (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) : UnitAddCircle)
  have hF_meas : Measurable F :=
    unitCircleHomeomorph.measurable.comp <| hmk.comp <| (measurable_circularQuantile ν).comp <|
      measurable_subtype_coe.comp (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).measurable
  have hF_coe : ∀ u : ℝ,
      F (u : UnitAddCircle) = unitCircleHomeomorph (circularQuantile ν u : UnitAddCircle) := by
    intro u; dsimp [F]; congr 1
    have hcoe : ((Int.fract u : ℝ) : UnitAddCircle) = (u : UnitAddCircle) := by
      rw [Int.fract, QuotientAddGroup.mk_sub]; simp
    have heq : (AddCircle.equivIco (1 : ℝ) 0 (u : UnitAddCircle) : ℝ) = Int.fract u := by
      rw [← hcoe]
      exact AddCircle.equivIco_coe_of_mem ⟨Int.fract_nonneg u, by linarith [Int.fract_lt_one u]⟩
    rw [heq]; conv_rhs => rw [← Int.fract_add_floor u, circularQuantile_add_int]
    rw [QuotientAddGroup.mk_add, show (((⌊u⌋ : ℤ) : ℝ) : UnitAddCircle) = 0 by simp, add_zero]
  have hshift : ∀ β : ℝ,
      μI.map (fun t : ℝ ↦ unitCircleHomeomorph (circularQuantile ν (t - β) : UnitAddCircle)) =
        (AddCircle.haarAddCircle : Measure UnitAddCircle).map F := fun β ↦ by
    have hcomp : (fun t : ℝ ↦
        unitCircleHomeomorph (circularQuantile ν (t - β) : UnitAddCircle)) =
        (F ∘ fun θ : UnitAddCircle ↦ θ - (β : UnitAddCircle)) ∘
          ((↑) : ℝ → UnitAddCircle) := funext fun t ↦ by
      simp only [Function.comp_apply, ← QuotientAddGroup.mk_sub, hF_coe]
    have hsub : Measurable (fun θ : UnitAddCircle ↦ θ - (β : UnitAddCircle)) :=
      measurable_id.sub measurable_const
    rw [hcomp, ← Measure.map_map (hF_meas.comp hsub) hmk,
      map_coe_unitAddCircle_restrict_Ioo, ← Measure.map_map hF_meas hsub, map_sub_right_eq_self]
  rw [hshift α, ← hshift 0]; simp only [sub_zero]
  rw [Measure.map_congr (by
    filter_upwards [circularQuantile_ae_eq_quantile_Ioo ν] with t ht; rw [ht])]
  let gC : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun x ↦ unitCircleHomeomorph (x : UnitAddCircle)
  have hg : Measurable gC := unitCircleHomeomorph.measurable.comp hmk
  rw [show (fun t : ℝ ↦ unitCircleHomeomorph ((angleMeasure ν).quantile t : UnitAddCircle)) =
      gC ∘ (angleMeasure ν).quantile from rfl,
    ← Measure.map_map hg (Measure.measurable_quantile _), Measure.map_quantile_volume_Ioo,
    angleMeasure_def, Measure.map_map hg measurable_angleParam,
    show gC ∘ angleParam = id from funext fun z ↦ unitCircleHomeomorph_coe_angleParam z,
    Measure.map_id]

private theorem integrable_cotCoupling_cost {h : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ici 0) h) (hmono : MonotoneOn h (Set.Ici 0))
    (γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsFiniteMeasure γ] :
    Integrable (fun q ↦
      h (dist (unitCircleHomeomorph.symm q.1) (unitCircleHomeomorph.symm q.2))) γ := by
  have hcont : Continuous fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      h (max (dist (unitCircleHomeomorph.symm q.1) (unitCircleHomeomorph.symm q.2)) 0) :=
    (continuous_comp_max_zero hconv hmono).comp
      ((unitCircleHomeomorph.symm.continuous.comp continuous_fst).dist
        (unitCircleHomeomorph.symm.continuous.comp continuous_snd))
  simpa only [max_eq_left (dist_nonneg (α := UnitAddCircle))] using
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem bddBelow_cotCouplingCost {h : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ici 0) h) (hmono : MonotoneOn h (Set.Ici 0))
    (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure μ] :
    BddBelow ((fun γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ↦
      ∫ q, h (dist (unitCircleHomeomorph.symm q.1) (unitCircleHomeomorph.symm q.2)) ∂γ) ''
      {γ | TauCeti.IsCoupling γ μ ν}) := by
  refine ⟨h 0, ?_⟩; rintro _ ⟨γ, hγ, rfl⟩
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  calc h 0 = ∫ _, h 0 ∂γ := by simp
    _ ≤ ∫ q, h (dist (unitCircleHomeomorph.symm q.1) (unitCircleHomeomorph.symm q.2)) ∂γ :=
      integral_mono (integrable_const _) (integrable_cotCoupling_cost hconv hmono γ)
        fun _ ↦ hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) dist_nonneg dist_nonneg

private theorem abs_circularQuantile_sub_shift_le
    (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (α u : ℝ) :
    |circularQuantile μ u - circularQuantile ν (u - α)| ≤ |α| + 2 := by
  obtain ⟨hlo1, hhi1⟩ := floor_le_circularQuantile_and_le_floor_add_one μ u
  obtain ⟨hlo2, hhi2⟩ := floor_le_circularQuantile_and_le_floor_add_one ν (u - α)
  obtain ⟨hα1, hα2⟩ := abs_le.mp (le_rfl : |α| ≤ |α|)
  rw [abs_le]; constructor <;> linarith [Int.floor_le u, Int.lt_floor_add_one u,
    Int.floor_le (u - α), Int.lt_floor_add_one (u - α)]

private theorem integrableOn_cotShift_integrand {h : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ici 0) h) (hmono : MonotoneOn h (Set.Ici 0)) (h0 : 0 ≤ h 0)
    (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (α : ℝ) {s : Set ℝ}
    (hs : volume s ≠ ∞) :
    IntegrableOn (fun x ↦ h |circularQuantile μ x - circularQuantile ν (x - α)|) s volume := by
  have hm : Measurable fun x ↦ h |circularQuantile μ x - circularQuantile ν (x - α)| :=
    measurable_comp_of_convexOn_monotoneOn hconv hmono
      (continuous_abs.measurable.comp ((measurable_circularQuantile μ).sub
        ((measurable_circularQuantile ν).comp (measurable_id.sub measurable_const))))
      fun _ ↦ abs_nonneg _
  refine IntegrableOn.of_bound hs.lt_top hm.aestronglyMeasurable (h (|α| + 2)) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (h0.trans (hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
    (abs_nonneg _) (abs_nonneg _)))]
  exact hmono (abs_nonneg _) (show (0 : ℝ) ≤ |α| + 2 by positivity)
    (abs_circularQuantile_sub_shift_le μ ν α x)

private theorem cotCouplingCost_le_cotShiftCost {h : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ici 0) h) (hmono : MonotoneOn h (Set.Ici 0)) (h0 : 0 ≤ h 0)
    (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    cotCouplingCost h μ ν ≤ cotShiftCost h μ ν := by
  rw [cotShiftCost_def]; refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨α, rfl⟩
  let μI : Measure ℝ := Measure.restrict volume (Set.Ioo (0 : ℝ) 1)
  let f : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun t ↦ unitCircleHomeomorph (circularQuantile μ t : UnitAddCircle)
  let g : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun t ↦ unitCircleHomeomorph (circularQuantile ν (t - α) : UnitAddCircle)
  have hmk : Measurable ((↑) : ℝ → UnitAddCircle) :=
    (AddCircle.continuous_mk' (1 : ℝ)).measurable
  have hf_meas : Measurable f :=
    unitCircleHomeomorph.measurable.comp (hmk.comp (measurable_circularQuantile μ))
  have hg_meas : Measurable g := unitCircleHomeomorph.measurable.comp
    (hmk.comp ((measurable_circularQuantile ν).comp (measurable_id.sub measurable_const)))
  let γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := μI.map fun t ↦ (f t, g t)
  have hγ : TauCeti.IsCoupling γ μ ν :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable hf_meas.aemeasurable hg_meas.aemeasurable
      (by simpa [f] using map_unitCircleHomeomorph_circularQuantile_shift μ 0)
      (map_unitCircleHomeomorph_circularQuantile_shift ν α)
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hint_eq : (∫ q, h (dist (unitCircleHomeomorph.symm q.1)
      (unitCircleHomeomorph.symm q.2)) ∂γ) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        h (dist (circularQuantile μ t : UnitAddCircle)
          (circularQuantile ν (t - α) : UnitAddCircle)) := by
    rw [integral_map (hf_meas.prodMk hg_meas).aemeasurable
      (integrable_cotCoupling_cost hconv hmono γ).aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun t ↦ by simp [f, g])
  have hdist_int : IntegrableOn (fun t ↦
      h (dist (circularQuantile μ t : UnitAddCircle)
        (circularQuantile ν (t - α) : UnitAddCircle))) (Set.Ioo (0 : ℝ) 1) volume := by
    refine IntegrableOn.of_bound measure_Ioo_lt_top (measurable_comp_of_convexOn_monotoneOn
      hconv hmono ((hmk.comp (measurable_circularQuantile μ)).dist (hmk.comp
        ((measurable_circularQuantile ν).comp (measurable_id.sub measurable_const))))
      fun _ ↦ dist_nonneg).aestronglyMeasurable (h (|α| + 2)) ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (h0.trans (hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      dist_nonneg dist_nonneg))]
    exact hmono dist_nonneg (show (0 : ℝ) ≤ |α| + 2 by positivity)
      ((dist_coe_unitAddCircle_le_abs _ _).trans (abs_circularQuantile_sub_shift_le μ ν α t))
  have hle_int : (∫ q, h (dist (unitCircleHomeomorph.symm q.1)
      (unitCircleHomeomorph.symm q.2)) ∂γ) ≤
      ∫ t in Set.Ioo (0 : ℝ) 1, h |circularQuantile μ t - circularQuantile ν (t - α)| := by
    rw [hint_eq]
    exact integral_mono hdist_int
      (integrableOn_cotShift_integrand hconv hmono h0 μ ν α measure_Ioo_lt_top.ne)
      fun t ↦ hmono dist_nonneg (abs_nonneg _) (dist_coe_unitAddCircle_le_abs _ _)
  rw [cotCouplingCost_def]
  exact (csInf_le (bddBelow_cotCouplingCost hconv hmono μ ν) ⟨γ, hγ, rfl⟩).trans hle_int

private theorem ofReal_sub_sub_add_ofReal_sub_sub_eq (x y r : ℝ) (hr : 0 ≤ r) :
    ENNReal.ofReal (y - x - r) + ENNReal.ofReal (x - y - r) =
      ENNReal.ofReal (max (|x - y| - r) 0) := by
  have heq : ∀ a : ℝ, ENNReal.ofReal a = ENNReal.ofReal (max a 0) := fun a ↦ by
    rcases le_total 0 a with ha | ha
    · rw [max_eq_left ha]
    · rw [max_eq_right ha, ENNReal.ofReal_of_nonpos ha, ENNReal.ofReal_zero]
  rcases le_total x y with hxy | hyx
  · rw [ENNReal.ofReal_of_nonpos (show x - y - r ≤ 0 by linarith), add_zero,
      abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, heq]
  · rw [ENNReal.ofReal_of_nonpos (show y - x - r ≤ 0 by linarith), zero_add,
      abs_of_nonneg (sub_nonneg.mpr hyx), heq]

private theorem integrable_of_bound_abs_sub {σ : Measure (ℝ × ℝ)} [IsFiniteMeasure σ]
    {h : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ici 0) h) (hmono : MonotoneOn h (Set.Ici 0))
    {M : ℝ} (hM : ∀ᵐ z ∂σ, |z.1 - z.2| ≤ M) :
    Integrable (fun z : ℝ × ℝ ↦ h |z.1 - z.2|) σ := by
  have hm : Measurable fun z : ℝ × ℝ ↦ h |z.1 - z.2| :=
    measurable_comp_of_convexOn_monotoneOn hconv hmono
      (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)) fun _ ↦ abs_nonneg _
  refine Integrable.of_mem_Icc (h 0) (h (max M 0)) hm.aemeasurable ?_
  filter_upwards [hM] with z hz
  exact ⟨hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (abs_nonneg _) (abs_nonneg _),
    hmono (abs_nonneg _) (le_max_right M 0) (hz.trans (le_max_left M 0))⟩

private theorem setIntegral_quantile_hinge_le {μ₁ ν₁ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁] {ρ : Measure (ℝ × ℝ)}
    (hρ : TauCeti.IsCoupling ρ μ₁ ν₁) {M : ℝ}
    (hsupp₁ : ∀ᵐ x ∂μ₁, x ∈ Set.Icc (-M) M) (hsupp₂ : ∀ᵐ y ∂ν₁, y ∈ Set.Icc (-M) M)
    {r : ℝ} (hr : 0 ≤ r) :
    ∫ t in Set.Ioo (0 : ℝ) 1, max (|μ₁.quantile t - ν₁.quantile t| - r) 0 ≤
      ∫ z, max (|z.1 - z.2| - r) 0 ∂ρ := by
  have hint : ∀ {σ : Measure (ℝ × ℝ)}, TauCeti.IsCoupling σ μ₁ ν₁ →
      Integrable (fun z : ℝ × ℝ ↦ max (|z.1 - z.2| - r) 0) σ := fun {σ} hσ ↦ by
    have _ : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
    refine Integrable.of_mem_Icc 0 (max (2 * M - r) 0) (by fun_prop) ?_
    filter_upwards [hσ.measurePreserving_fst.quasiMeasurePreserving.ae hsupp₁,
      hσ.measurePreserving_snd.quasiMeasurePreserving.ae hsupp₂] with z hz1 hz2
    have hbd : |z.1 - z.2| ≤ 2 * M := by
      rw [abs_le]; constructor <;> linarith [hz1.1, hz1.2, hz2.1, hz2.2]
    exact ⟨le_max_right _ _, max_le_max (sub_le_sub_right hbd r) le_rfl⟩
  have hl1 := TauCeti.lintegral_ofReal_sub_sub_quantileCoupling_le hρ r
  have hl2 := TauCeti.lintegral_ofReal_sub_sub_quantileCoupling_le hρ.swap r
  have hf : Measurable fun z : ℝ × ℝ ↦ ENNReal.ofReal (z.2 - z.1 - r) := by fun_prop
  rw [← Measure.map_swap_quantileCoupling, lintegral_map hf measurable_swap,
    lintegral_map hf measurable_swap] at hl2
  simp only [Prod.fst_swap, Prod.snd_swap] at hl2
  have hsum := add_le_add hl1 hl2
  rw [← lintegral_add_left (by fun_prop), ← lintegral_add_left (by fun_prop)] at hsum
  simp_rw [ofReal_sub_sub_add_ofReal_sub_sub_eq _ _ r hr] at hsum
  have hqC := Measure.isCoupling_quantileCoupling μ₁ ν₁
  rw [← ofReal_integral_eq_lintegral_ofReal (hint hqC) (.of_forall fun _ ↦ le_max_right _ _),
    ← ofReal_integral_eq_lintegral_ofReal (hint hρ) (.of_forall fun _ ↦ le_max_right _ _)]
    at hsum
  have hsum' := (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun z : ℝ × ℝ ↦ le_max_right (|z.1 - z.2| - r) 0)).mp hsum
  have hlhs : ∫ z, max (|z.1 - z.2| - r) 0 ∂μ₁.quantileCoupling ν₁ =
      ∫ t in Set.Ioo (0 : ℝ) 1, max (|μ₁.quantile t - ν₁.quantile t| - r) 0 := by
    rw [Measure.quantileCoupling_def, integral_map
      ((Measure.measurable_quantile μ₁).prodMk (Measure.measurable_quantile ν₁)).aemeasurable
      (by fun_prop : Measurable fun z : ℝ × ℝ ↦ max (|z.1 - z.2| - r) 0).aestronglyMeasurable]
  exact hlhs ▸ hsum'

private theorem secant_interpolant_eval {h : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (n : ℕ)
    (hn : 0 < n) {t : ℝ} (ht0 : 0 ≤ t) (htM : t ≤ (n : ℝ) * δ) :
    let s : ℕ → ℝ := fun k ↦ (h ((k + 1 : ℝ) * δ) - h ((k : ℝ) * δ)) / δ
    let j : ℕ := min (n - 1) ⌊t / δ⌋₊
    j < n ∧ (j : ℝ) * δ ≤ t ∧ t ≤ ((j + 1 : ℝ)) * δ ∧
      h 0 + s 0 * t + ∑ k ∈ Finset.Ico 1 n, (s k - s (k - 1)) * max (t - (k : ℝ) * δ) 0 =
        h ((j : ℝ) * δ) + s j * (t - (j : ℝ) * δ) := by
  intro s j
  have hj_lt : j < n := Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hn Nat.one_pos)
  have hj_lo : (j : ℝ) * δ ≤ t :=
    (le_div_iff₀ hδ).mp ((show (j : ℝ) ≤ (⌊t / δ⌋₊ : ℝ) by exact_mod_cast min_le_right _ _).trans
      (Nat.floor_le (div_nonneg ht0 hδ.le)))
  have hj_hi : t ≤ ((j + 1 : ℝ)) * δ := by
    by_cases hle : ⌊t / δ⌋₊ ≤ n - 1
    · rw [show j = ⌊t / δ⌋₊ from min_eq_right hle]
      exact ((div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (t / δ))).le
    · rw [show j = n - 1 from min_eq_left (le_of_not_ge hle),
        show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by exact_mod_cast Nat.sub_add_cancel hn]; exact htM
  refine ⟨hj_lt, hj_lo, hj_hi, ?_⟩
  have hsplit : Finset.Ico 1 n = Finset.Ico 1 (j + 1) ∪ Finset.Ico (j + 1) n := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico 1 (j + 1)) (Finset.Ico (j + 1) n) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Ico] at hk1 hk2; omega
  have hzero : ∑ k ∈ Finset.Ico (j + 1) n, (s k - s (k - 1)) * max (t - (k : ℝ) * δ) 0 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hle : ((j + 1 : ℝ)) * δ ≤ (k : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_Ico.mp hk).1) hδ.le
      rw [max_eq_right (by linarith), mul_zero]
  have hpos : ∑ k ∈ Finset.Ico 1 (j + 1), (s k - s (k - 1)) * max (t - (k : ℝ) * δ) 0 =
      ∑ k ∈ Finset.Ico 1 (j + 1), (s k - s (k - 1)) * (t - (k : ℝ) * δ) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk_le : (k : ℝ) ≤ (j : ℝ) :=
        by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
      rw [max_eq_left (by linarith [mul_le_mul_of_nonneg_right hk_le hδ.le])]
  rw [hsplit, Finset.sum_union hdisj, hzero, add_zero, hpos]
  clear hsplit hdisj hzero hpos hj_lo hj_hi hj_lt ht0 htM
  induction j with
  | zero => simp [s]
  | succ m ih =>
    have hico : Finset.Ico 1 (m + 1 + 1) = Finset.Ico 1 (m + 1) ∪ {m + 1} := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hico, Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp)),
      Finset.sum_singleton, ← add_assoc, ih]
    have hsm : s m * δ = h (((m : ℝ) + 1) * δ) - h ((m : ℝ) * δ) := by dsimp [s]; field_simp
    push_cast; linarith [hsm]

private theorem setIntegral_quantile_sub_le_integral_coupling {h : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ici 0) h) (hmono : MonotoneOn h (Set.Ici 0)) (h0 : 0 ≤ h 0)
    {μ₁ ν₁ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    {ρ : Measure (ℝ × ℝ)} (hρ : TauCeti.IsCoupling ρ μ₁ ν₁) {M : ℝ} (hM : 0 < M)
    (hsupp₁ : ∀ᵐ x ∂μ₁, x ∈ Set.Icc (-M) M) (hsupp₂ : ∀ᵐ y ∂ν₁, y ∈ Set.Icc (-M) M) :
    ∫ t in Set.Ioo (0 : ℝ) 1, h |μ₁.quantile t - ν₁.quantile t| ≤ ∫ z, h |z.1 - z.2| ∂ρ := by
  have _ : IsProbabilityMeasure ρ := hρ.isProbabilityMeasure
  let B : ℝ := 2 * M
  have hB : 0 < B := by dsimp [B]; linarith
  have hq_mem : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |μ₁.quantile t - ν₁.quantile t| ≤ B := fun t ht ↦ by
    have h1 := Set.OrdConnected.quantile_mem Set.ordConnected_Icc hsupp₁ ht.1 ht.2
    have h2 := Set.OrdConnected.quantile_mem Set.ordConnected_Icc hsupp₂ ht.1 ht.2
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hz_mem : ∀ᵐ z ∂ρ, |z.1 - z.2| ≤ B := by
    filter_upwards [hρ.measurePreserving_fst.quasiMeasurePreserving.ae hsupp₁,
      hρ.measurePreserving_snd.quasiMeasurePreserving.ae hsupp₂] with z hz1 hz2
    rw [abs_le]; constructor <;> linarith [hz1.1, hz1.2, hz2.1, hz2.2]
  have hunif : UniformContinuousOn h (Set.Icc 0 B) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      ((continuousOn_Ici_of_convexOn_monotoneOn hconv hmono).mono Set.Icc_subset_Ici_self)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨η, hη, hη_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
  obtain ⟨n, hn_pos, hn_lt⟩ : ∃ n : ℕ, 0 < n ∧ B / n < η := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hη hB)
    refine ⟨n + 1, Nat.succ_pos n, ?_⟩
    calc B / ((n + 1 : ℕ) : ℝ) = B * ((n : ℝ) + 1)⁻¹ := by push_cast; ring
      _ < B * (η / B) := mul_lt_mul_of_pos_left (by simpa [one_div] using hn) hB
      _ = η := mul_div_cancel₀ η hB.ne'
  let δ : ℝ := B / n
  have hδ : 0 < δ := div_pos hB (by exact_mod_cast hn_pos)
  have hnδ : (n : ℝ) * δ = B := by dsimp [δ]; field_simp
  let s : ℕ → ℝ := fun k ↦ (h ((k + 1 : ℝ) * δ) - h ((k : ℝ) * δ)) / δ
  let hn : ℝ → ℝ := fun t ↦
    h 0 + s 0 * t + ∑ k ∈ Finset.Ico 1 n, (s k - s (k - 1)) * max (t - (k : ℝ) * δ) 0
  have hs0 : 0 ≤ s 0 := by
    dsimp [s]; norm_num
    exact div_nonneg (sub_nonneg.mpr (hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hδ.le hδ.le)) hδ.le
  have hsk : ∀ k ∈ Finset.Ico 1 n, 0 ≤ s k - s (k - 1) := fun k hk ↦ by
    have hmid : (1 / 2 : ℝ) • (((k - 1 : ℕ) : ℝ) * δ) + (1 / 2 : ℝ) • ((k + 1 : ℝ) * δ) =
        (k : ℝ) * δ := by
      rw [Nat.cast_pred (Finset.mem_Ico.mp hk).1, smul_eq_mul, smul_eq_mul]; ring
    have hcv := hconv.2
      (show (((k - 1 : ℕ) : ℝ) * δ) ∈ Set.Ici 0 from Set.mem_Ici.mpr (by positivity))
      (show ((k + 1 : ℝ) * δ) ∈ Set.Ici 0 from Set.mem_Ici.mpr (by positivity))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid, smul_eq_mul, smul_eq_mul] at hcv
    have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      rw [Nat.cast_pred (Finset.mem_Ico.mp hk).1]; ring
    dsimp [s]; rw [hcast, sub_nonneg]
    exact div_le_div_of_nonneg_right (by linarith) hδ.le
  have h_le_hn : ∀ t ∈ Set.Icc 0 B, h t ≤ hn t := fun t ht ↦ by
    let j : ℕ := min (n - 1) ⌊t / δ⌋₊
    obtain ⟨_, hj_lo, hj_hi, heval⟩ := secant_interpolant_eval hδ n hn_pos ht.1 (hnδ ▸ ht.2)
    change hn t = _ at heval; rw [heval]
    let θ : ℝ := (t - (j : ℝ) * δ) / δ
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hj_lo) hδ.le
    have hθ1 : θ ≤ 1 := (div_le_one hδ).mpr (by linarith)
    have hcv := hconv.2
      (show ((j : ℝ) * δ) ∈ Set.Ici 0 from Set.mem_Ici.mpr (by positivity))
      (show (((j + 1 : ℝ)) * δ) ∈ Set.Ici 0 from Set.mem_Ici.mpr (by positivity))
      (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
    rw [show (1 - θ) • ((j : ℝ) * δ) + θ • (((j + 1 : ℝ)) * δ) = t by
      simp only [θ, smul_eq_mul]; field_simp; ring] at hcv
    refine hcv.trans_eq ?_
    simp only [j, θ, smul_eq_mul]; field_simp; ring
  have hn_le_h_add : ∀ t ∈ Set.Icc 0 B, hn t ≤ h t + ε := fun t ht ↦ by
    let j : ℕ := min (n - 1) ⌊t / δ⌋₊
    obtain ⟨hj_lt, hj_lo, hj_hi, heval⟩ := secant_interpolant_eval hδ n hn_pos ht.1 (hnδ ▸ ht.2)
    change hn t = _ at heval
    have hj_mem : (j : ℝ) * δ ∈ Set.Icc 0 B :=
      ⟨by positivity, hnδ ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hj_lt.le) hδ.le⟩
    have hj1_mem : (j + 1 : ℝ) * δ ∈ Set.Icc 0 B :=
      ⟨by positivity, hnδ ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hj_lt) hδ.le⟩
    have hsj : 0 ≤ s j := div_nonneg (sub_nonneg.mpr (hmono (Set.mem_Ici.mpr (by positivity))
      (Set.mem_Ici.mpr (by positivity)) (by linarith))) hδ.le
    have hsj_eq : s j * δ = h ((j + 1 : ℝ) * δ) - h ((j : ℝ) * δ) := by dsimp [s]; field_simp
    have hhn_le : hn t ≤ h ((j + 1 : ℝ) * δ) := by
      rw [heval]; linarith [mul_le_mul_of_nonneg_left (by linarith : t - (j : ℝ) * δ ≤ δ) hsj]
    have hdiff_lt := hη_unif _ hj_mem _ hj1_mem (by
      rw [Real.dist_eq, show (j : ℝ) * δ - (j + 1 : ℝ) * δ = -δ by ring, abs_neg, abs_of_pos hδ]
      exact hn_lt)
    rw [Real.dist_eq] at hdiff_lt
    linarith [(abs_lt.mp hdiff_lt).1, hmono hj_mem.1 ht.1 hj_lo]
  have hq_int : ∀ (φ : ℝ → ℝ) (C : ℝ), Measurable φ → (∀ x ∈ Set.Icc 0 B, |φ x| ≤ C) →
      Integrable (fun t ↦ φ |μ₁.quantile t - ν₁.quantile t|)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun φ C hφ hC ↦
    IntegrableOn.of_bound measure_Ioo_lt_top (hφ.comp (continuous_abs.measurable.comp
      ((Measure.measurable_quantile μ₁).sub
        (Measure.measurable_quantile ν₁)))).aestronglyMeasurable
      C (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        simpa [Real.norm_eq_abs] using hC _ ⟨abs_nonneg _, hq_mem t ht⟩)
  have hρ_int : ∀ (φ : ℝ → ℝ) (C : ℝ), Measurable φ → (∀ x ∈ Set.Icc 0 B, |φ x| ≤ C) →
      Integrable (fun z : ℝ × ℝ ↦ φ |z.1 - z.2|) ρ := fun φ C hφ hC ↦ by
    refine Integrable.of_mem_Icc (-C) C
      (hφ.comp (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))).aemeasurable
      ?_
    filter_upwards [hz_mem] with z hz; exact abs_le.mp (hC _ ⟨abs_nonneg _, hz⟩)
  have hhn_meas : Measurable hn :=
    (measurable_const.add (measurable_const.mul measurable_id)).add
      (Finset.measurable_sum _ fun k _ ↦
        measurable_const.mul ((measurable_id.sub measurable_const).max measurable_const))
  have hhn_bd : ∀ x ∈ Set.Icc 0 B, |hn x| ≤ h B + ε := fun x hx ↦ by
    rw [abs_of_nonneg ((h0.trans (hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx.1 hx.1)).trans
      (h_le_hn x hx))]
    linarith [hn_le_h_add x hx, hmono hx.1 hB.le hx.2]
  have hid_bd : ∀ x ∈ Set.Icc 0 B, |x| ≤ B := fun x hx ↦ by rw [abs_of_nonneg hx.1]; exact hx.2
  have hhinge_bd : ∀ k : ℕ, ∀ x ∈ Set.Icc 0 B, |max (x - (k : ℝ) * δ) 0| ≤ B := fun k x hx ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [hx.2, show (0 : ℝ) ≤ (k : ℝ) * δ by positivity]) hB.le
  have hq_abs := hq_int (fun x ↦ x) B measurable_id hid_bd
  have hq_max := fun k : ℕ ↦ hq_int (fun x ↦ max (x - (k : ℝ) * δ) 0) B
    ((measurable_id.sub measurable_const).max measurable_const) (hhinge_bd k)
  have hρ_h := integrable_of_bound_abs_sub hconv hmono hz_mem
  have hρ_abs := hρ_int (fun x ↦ x) B measurable_id hid_bd
  have hρ_max := fun k : ℕ ↦ hρ_int (fun x ↦ max (x - (k : ℝ) * δ) 0) B
    ((measurable_id.sub measurable_const).max measurable_const) (hhinge_bd k)
  have h1 : ∫ t in Set.Ioo (0 : ℝ) 1, h |μ₁.quantile t - ν₁.quantile t| ≤
      ∫ t in Set.Ioo (0 : ℝ) 1, hn |μ₁.quantile t - ν₁.quantile t| :=
    integral_mono_ae ((hq_int (fun x ↦ h (max x 0)) (h B)
        (continuous_comp_max_zero hconv hmono).measurable fun x hx ↦ by
          rw [max_eq_left hx.1, abs_of_nonneg (h0.trans (hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
            hx.1 hx.1))]
          exact hmono hx.1 hB.le hx.2).congr (.of_forall fun t ↦ by
        dsimp only; rw [max_eq_left (abs_nonneg _)]))
      (hq_int hn (h B + ε) hhn_meas hhn_bd)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact h_le_hn _ ⟨abs_nonneg _, hq_mem t ht⟩)
  have h2_q : ∫ t in Set.Ioo (0 : ℝ) 1, hn |μ₁.quantile t - ν₁.quantile t| =
      h 0 + s 0 * (∫ t in Set.Ioo (0 : ℝ) 1, |μ₁.quantile t - ν₁.quantile t|) +
        ∑ k ∈ Finset.Ico 1 n, (s k - s (k - 1)) *
          ∫ t in Set.Ioo (0 : ℝ) 1, max (|μ₁.quantile t - ν₁.quantile t| - (k : ℝ) * δ) 0 := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ h 0) (Set.Ioo (0 : ℝ) 1) volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have h0a : Integrable (fun t ↦ h 0 + s 0 * |μ₁.quantile t - ν₁.quantile t|)
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := hconst.add (hq_abs.const_mul _)
    dsimp [hn]
    rw [integral_add h0a (integrable_finsetSum _ fun k _ ↦ (hq_max k).const_mul _),
      integral_add hconst (hq_abs.const_mul _), setIntegral_const, Measure.real_def,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num), sub_zero, one_smul,
      integral_const_mul, integral_finsetSum _ fun k _ ↦ (hq_max k).const_mul _]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have h2_ρ : ∫ z, hn |z.1 - z.2| ∂ρ =
      h 0 + s 0 * (∫ z, |z.1 - z.2| ∂ρ) +
        ∑ k ∈ Finset.Ico 1 n, (s k - s (k - 1)) *
          ∫ z, max (|z.1 - z.2| - (k : ℝ) * δ) 0 ∂ρ := by
    have h0a : Integrable (fun z : ℝ × ℝ ↦ h 0 + s 0 * |z.1 - z.2|) ρ :=
      (integrable_const (h 0)).add (hρ_abs.const_mul _)
    dsimp [hn]
    rw [integral_add h0a (integrable_finsetSum _ fun k _ ↦ (hρ_max k).const_mul _),
      integral_add (integrable_const (h 0)) (hρ_abs.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_finsetSum _ fun k _ ↦ (hρ_max k).const_mul _]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have h2 : ∫ t in Set.Ioo (0 : ℝ) 1, hn |μ₁.quantile t - ν₁.quantile t| ≤
      ∫ z, hn |z.1 - z.2| ∂ρ := by
    rw [h2_q, h2_ρ]
    refine add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hs0) _)
      (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (hsk k hk))
    · simpa using setIntegral_quantile_hinge_le hρ hsupp₁ hsupp₂ (r := 0) le_rfl
    · exact setIntegral_quantile_hinge_le hρ hsupp₁ hsupp₂ (by positivity)
  have hρ_h_eps : Integrable (fun z : ℝ × ℝ ↦ h |z.1 - z.2| + ε) ρ :=
    hρ_h.add (integrable_const ε)
  have h3 : ∫ z, hn |z.1 - z.2| ∂ρ ≤ (∫ z, h |z.1 - z.2| ∂ρ) + ε :=
    (integral_mono_ae (hρ_int hn (h B + ε) hhn_meas hhn_bd) hρ_h_eps
      (by filter_upwards [hz_mem] with z hz; exact hn_le_h_add _ ⟨abs_nonneg _, hz⟩)).trans_eq
      (by rw [integral_add hρ_h (integrable_const ε), integral_const, probReal_univ, one_smul])
  exact (h1.trans h2).trans h3

private theorem kShift_mem_Icc {u v : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    (hv : v ∈ Set.Ico (0 : ℝ) 1) :
    (-1 : ℤ) ≤ round (u - v) ∧ round (u - v) ≤ 1 := by
  rw [round_eq]
  have h1 : (-1 : ℝ) < u - v + 1 / 2 := by linarith [hu.1, hv.2]
  have h2 : u - v + 1 / 2 < (2 : ℤ) := by norm_num; linarith [hu.2, hv.1]
  exact ⟨Int.le_floor.mpr (by norm_num; linarith),
    by have hlt : ⌊u - v + 1 / 2⌋ < 2 := Int.floor_lt.mpr h2; omega⟩

private theorem measurable_round_sub_int : Measurable fun p : ℝ × ℝ ↦ round (p.1 - p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ round (p.1 - p.2)) = fun p ↦ ⌊p.1 - p.2 + 1 / 2⌋ :=
    funext fun p ↦ round_eq (p.1 - p.2)
  rw [heq]
  exact (Int.floor_mono (R := ℝ)).measurable.comp
    ((measurable_fst.sub measurable_snd).add measurable_const)

private noncomputable def shiftMap (j : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + (j : ℝ), p.2 + (round (p.1 - p.2) : ℝ) + (j : ℝ))

private theorem measurable_shiftMap (j : ℕ) : Measurable (shiftMap j) :=
  (measurable_fst.add measurable_const).prodMk
    ((measurable_snd.add (measurable_from_top.comp measurable_round_sub_int)).add
      measurable_const)

private noncomputable def truncLiftPlan (π₀ : Measure (ℝ × ℝ)) (N : ℕ) : Measure (ℝ × ℝ) :=
  ((N : ℝ≥0∞)⁻¹) • ∑ j ∈ Finset.range N, π₀.map (shiftMap j)

private theorem isProbabilityMeasure_truncLiftPlan (π₀ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure π₀] {N : ℕ} (hN : 0 < N) :
    IsProbabilityMeasure (truncLiftPlan π₀ N) := by
  refine ⟨?_⟩
  rw [truncLiftPlan, smul_apply, measure_finset_sum_apply]
  have heach : ∀ j ∈ Finset.range N, (π₀.map (shiftMap j)) Set.univ = 1 := fun j _ ↦ by
    rw [Measure.map_apply (measurable_shiftMap j) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    smul_eq_mul, ENNReal.inv_mul_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top N)]

private theorem integral_truncLiftPlan {h : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Set.Ici 0) h) (hmono : MonotoneOn h (Set.Ici 0))
    (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    {γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)}
    (hγ : TauCeti.IsCoupling γ μ ν) [IsProbabilityMeasure μ] {N : ℕ} (hN : 0 < N) :
    let π₀ : Measure (ℝ × ℝ) := γ.map fun q ↦ (angleParam q.1, angleParam q.2)
    ∫ z, h |z.1 - z.2| ∂(truncLiftPlan π₀ N) =
      ∫ q, h (dist (unitCircleHomeomorph.symm q.1) (unitCircleHomeomorph.symm q.2)) ∂γ := by
  intro π₀; have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hπ₀_meas : Measurable (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (angleParam q.1, angleParam q.2)) :=
    (measurable_angleParam.comp measurable_fst).prodMk (measurable_angleParam.comp measurable_snd)
  have _ : IsProbabilityMeasure π₀ :=
    (Measure.isProbabilityMeasure_map_iff hπ₀_meas.aemeasurable).mpr inferInstance
  have hshift_diff : ∀ (j : ℕ) (p : ℝ × ℝ),
      |(shiftMap j p).1 - (shiftMap j p).2| =
        dist (p.1 : UnitAddCircle) (p.2 : UnitAddCircle) := fun j p ↦ by
    dsimp [shiftMap]
    rw [show p.1 + (j : ℝ) - (p.2 + (round (p.1 - p.2) : ℝ) + (j : ℝ)) =
      p.1 - (p.2 + (round (p.1 - p.2) : ℝ)) by ring, dist_eq_norm, ← QuotientAddGroup.mk_sub,
      UnitAddCircle.norm_eq]
    ring_nf
  have hf_meas : Measurable fun z : ℝ × ℝ ↦ h |z.1 - z.2| :=
    measurable_comp_of_convexOn_monotoneOn hconv hmono
      (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)) fun _ ↦ abs_nonneg _
  have hint_j : ∀ j : ℕ, Integrable (fun z : ℝ × ℝ ↦ h |z.1 - z.2|) (π₀.map (shiftMap j)) :=
    fun j ↦ integrable_of_bound_abs_sub hconv hmono (M := 1 / 2)
      ((ae_map_iff (measurable_shiftMap j).aemeasurable
        (measurableSet_le (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))
          measurable_const)).mpr (.of_forall fun p ↦ by
        dsimp only [Function.comp_apply, Pi.sub_apply]
        rw [hshift_diff, dist_eq_norm]
        simpa using AddCircle.norm_le_half_period (1 : ℝ) (x := (p.1 : UnitAddCircle) - p.2)
          one_ne_zero))
  rw [truncLiftPlan, integral_smul_measure, integral_finsetSum_measure (fun j _ ↦ hint_j j)]
  have heach : ∀ j ∈ Finset.range N, (∫ z, h |z.1 - z.2| ∂(π₀.map (shiftMap j))) =
      ∫ q, h (dist (unitCircleHomeomorph.symm q.1) (unitCircleHomeomorph.symm q.2)) ∂γ :=
    fun j _ ↦ by
      rw [integral_map (measurable_shiftMap j).aemeasurable hf_meas.aestronglyMeasurable]
      have hcomp : (fun p : ℝ × ℝ ↦ h |(shiftMap j p).1 - (shiftMap j p).2|) =
          fun p : ℝ × ℝ ↦ h (dist (p.1 : UnitAddCircle) (p.2 : UnitAddCircle)) :=
        funext fun p ↦ by rw [hshift_diff]
      have hmk : Measurable ((↑) : ℝ → UnitAddCircle) := (AddCircle.continuous_mk' 1).measurable
      have hdist_meas : Measurable fun p : ℝ × ℝ ↦
          h (dist (p.1 : UnitAddCircle) (p.2 : UnitAddCircle)) :=
        measurable_comp_of_convexOn_monotoneOn hconv hmono
          ((hmk.comp measurable_fst).dist (hmk.comp measurable_snd)) fun _ ↦ dist_nonneg
      rw [hcomp, integral_map hπ₀_meas.aemeasurable hdist_meas.aestronglyMeasurable]
      exact integral_congr_ae (.of_forall fun q ↦ by simp)
  rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_range, nsmul_eq_mul, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast hN.ne'), one_mul]

private theorem truncLiftPlan_ae_mem (π₀ : Measure (ℝ × ℝ))
    (hπ₀ : ∀ᵐ p ∂π₀, p.1 ∈ Set.Ico (0 : ℝ) 1 ∧ p.2 ∈ Set.Ico (0 : ℝ) 1) {N : ℕ} :
    ∀ᵐ z ∂truncLiftPlan π₀ N,
      z.1 ∈ Set.Icc (-1 : ℝ) (N + 1) ∧ z.2 ∈ Set.Icc (-1 : ℝ) (N + 1) := by
  let S : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) (N + 1) ×ˢ Set.Icc (-1 : ℝ) (N + 1)
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  change ∀ᵐ z ∂truncLiftPlan π₀ N, z ∈ S
  rw [ae_iff, truncLiftPlan, smul_apply, measure_finset_sum_apply]
  have hzero : ∀ j ∈ Finset.range N, (π₀.map (shiftMap j)) Sᶜ = 0 := fun j hj ↦ by
    rw [Measure.map_apply (measurable_shiftMap j) hS.compl]
    refine measure_mono_null (t := {p : ℝ × ℝ | p.1 ∈ Set.Ico (0 : ℝ) 1 ∧
        p.2 ∈ Set.Ico (0 : ℝ) 1}ᶜ) (fun p hp hp0 ↦ hp ?_) (ae_iff.mp hπ₀)
    change p.1 ∈ Set.Ico (0 : ℝ) 1 ∧ p.2 ∈ Set.Ico (0 : ℝ) 1 at hp0
    obtain ⟨hk1, hk2⟩ := kShift_mem_Icc hp0.1 hp0.2
    have hk1' : (-1 : ℝ) ≤ (round (p.1 - p.2) : ℝ) := by exact_mod_cast hk1
    have hk2' : (round (p.1 - p.2) : ℝ) ≤ 1 := by exact_mod_cast hk2
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hjN : (j : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hj
    dsimp [S, shiftMap]
    exact ⟨⟨by linarith [hp0.1.1], by linarith [hp0.1.2]⟩,
      ⟨by linarith [hp0.2.1], by linarith [hp0.2.2]⟩⟩
  change ((N : ℝ≥0∞)⁻¹) * ∑ j ∈ Finset.range N, (π₀.map (shiftMap j)) Sᶜ = 0
  rw [Finset.sum_eq_zero hzero, mul_zero]

private theorem ae_mem_Ioo_quantile_eq_upperQuantile (σ : Measure ℝ) :
    σ.quantile =ᵐ[Measure.restrict volume (Set.Ioo (0 : ℝ) 1)] σ.upperQuantile := by
  let S : Set ℝ :=
    {t ∈ Set.Ioo (0 : ℝ) 1 | ¬ ContinuousWithinAt σ.quantile (Set.Ioo 0 1) t}
  have hzero : Measure.restrict volume (Set.Ioo (0 : ℝ) 1) S = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le (Set.Ioo (0 : ℝ) 1) S).trans_eq
      ((Measure.monotoneOn_quantile σ).countable_not_continuousWithinAt.measure_zero volume))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, compl_mem_ae_iff.mpr hzero] with t ht hcont
  have hcontAt : ContinuousAt σ.quantile t :=
    (show ContinuousWithinAt σ.quantile (Set.Ioo 0 1) t from
      by_contra fun h ↦ hcont ⟨ht, h⟩).continuousAt (isOpen_Ioo.mem_nhds ht)
  exact (Measure.upperQuantile_eq_quantile_of_continuousWithinAt σ
    hcontAt.continuousWithinAt).symm

private theorem nonempty_setOf_lt_circularCdf_local
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) (u : ℝ) :
    {x : ℝ | u < circularCdf μ x}.Nonempty := by
  refine ⟨((⌊u⌋ + 1 : ℤ) : ℝ), ?_⟩; change u < circularCdf μ ((⌊u⌋ + 1 : ℤ) : ℝ)
  rw [show circularCdf μ ((⌊u⌋ + 1 : ℤ) : ℝ) = ((⌊u⌋ + 1 : ℤ) : ℝ) by
    simpa using circularCdf_add_int μ 0 (⌊u⌋ + 1)]
  push_cast; exact Int.lt_floor_add_one u

private theorem bddBelow_setOf_lt_circularCdf_local
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure μ]
    (u : ℝ) : BddBelow {x : ℝ | u < circularCdf μ x} := by
  refine ⟨(⌊u⌋ : ℝ), fun x hx ↦ ?_⟩; change u < circularCdf μ x at hx
  by_contra hlt; push Not at hlt
  have hle : circularCdf μ x ≤ (⌊u⌋ : ℝ) :=
    (monotone_circularCdf μ hlt.le).trans_eq (by simpa using circularCdf_add_int μ 0 ⌊u⌋)
  linarith [hx, Int.floor_le u]

private theorem sum_range_ind_add_le {u y : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    {N : ℕ} (hy0 : 0 ≤ y) (hyN : y < N) :
    ∑ j ∈ Finset.range N, (if u + (j : ℝ) ≤ y then (1 : ℝ) else 0) =
      (⌊y⌋ : ℝ) + if u ≤ Int.fract y then (1 : ℝ) else 0 := by
  let m : ℕ := ⌊y⌋₊
  have hm_lt : m < N := (Nat.floor_lt hy0).mpr hyN
  have hm_cast : (m : ℝ) = (⌊y⌋ : ℝ) := by exact_mod_cast Int.natCast_floor_eq_floor hy0
  have h1 : Finset.range N = Finset.range (m + 1) ∪ Finset.Ico (m + 1) N := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) N) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    simp only [Finset.mem_range, Finset.mem_Ico] at *; omega
  rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
  have hs1 : ∑ j ∈ Finset.range m, (if u + (j : ℝ) ≤ y then (1 : ℝ) else 0) = (m : ℝ) := by
    have heach : ∀ j ∈ Finset.range m, (if u + (j : ℝ) ≤ y then (1 : ℝ) else 0) = 1 :=
      fun j hj ↦ ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (by
        have hj' : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
        linarith [hu.2, hm_cast, Int.floor_le y]))
    rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hs2 : (if u + (m : ℝ) ≤ y then (1 : ℝ) else 0) =
      if u ≤ Int.fract y then (1 : ℝ) else 0 := by
    congr 1; simp only [Int.fract, hm_cast]
    exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hs3 : ∑ j ∈ Finset.Ico (m + 1) N, (if u + (j : ℝ) ≤ y then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun hle ↦ False.elim (by
      have hj' : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
      linarith [hu.1, hm_cast, Int.lt_floor_add_one y, hle])
  rw [hs1, hs2, hs3, add_zero, hm_cast]

private theorem sum_range_ind_shift_add_le {u y : ℝ} {k : ℤ} {N : ℕ}
    (hu : u ∈ Set.Ico (0 : ℝ) 1) (hk : (-1 : ℤ) ≤ k ∧ k ≤ 1)
    (hy1 : 1 ≤ y) (hyN : y < (N : ℝ) - 1) :
    ∑ j ∈ Finset.range N, (if u + (k : ℝ) + (j : ℝ) ≤ y then (1 : ℝ) else 0) =
      (⌊y⌋ : ℝ) + (if u ≤ Int.fract y then (1 : ℝ) else 0) + -(k : ℝ) := by
  have hk1 : (-1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
  have hk2 : (k : ℝ) ≤ 1 := by exact_mod_cast hk.2
  have heq : ∑ j ∈ Finset.range N, (if u + (k : ℝ) + (j : ℝ) ≤ y then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.range N, (if u + (j : ℝ) ≤ y - (k : ℝ) then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by
      congr 1; exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq, sum_range_ind_add_le hu (by linarith) (by linarith),
    Int.floor_sub_intCast, Int.fract_sub_intCast]
  push_cast; ring

private theorem floor_add_cdf_angleMeasure_le_circularCdf_add
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure μ]
    (y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (⌊y⌋ : ℝ) + cdf (angleMeasure μ) (Int.fract y) ≤ circularCdf μ (y + ε) := by
  rcases (Int.floor_mono (by linarith : y ≤ y + ε)).eq_or_lt with hfl | hfl
  · have hfr : Int.fract (y + ε) = Int.fract y + ε := by rw [Int.fract, Int.fract, hfl]; ring
    have hnull : angleMeasure μ (Set.Iic (Int.fract y) \ Set.Ico 0 (Int.fract (y + ε))) = 0 :=
      measure_mono_null
        (show Set.Iic (Int.fract y) \ Set.Ico 0 (Int.fract (y + ε)) ⊆ (Set.Ico (0 : ℝ) 1)ᶜ from
          fun z hz hmem ↦ hz.2 ⟨hmem.1, by linarith [Set.mem_Iic.mp hz.1, hfr, hε]⟩)
        (angleMeasure_compl_Ico μ)
    have hle_m : angleMeasure μ (Set.Iic (Int.fract y)) ≤
        angleMeasure μ (Set.Ico 0 (Int.fract (y + ε))) :=
      (measure_mono (t := Set.Ico 0 (Int.fract (y + ε)) ∪
          (Set.Iic (Int.fract y) \ Set.Ico 0 (Int.fract (y + ε)))) fun z hz ↦ by
        by_cases hm : z ∈ Set.Ico 0 (Int.fract (y + ε))
        · exact Or.inl hm
        · exact Or.inr ⟨hz, hm⟩).trans
        ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero]))
    have hle_real : cdf (angleMeasure μ) (Int.fract y) ≤
        (angleMeasure μ).real (Set.Ico 0 (Int.fract (y + ε))) := by
      rw [cdf_eq_real]; exact ENNReal.toReal_mono (measure_ne_top _ _) hle_m
    rw [circularCdf_apply, ← hfl]; linarith
  · have hfl_le : (⌊y⌋ : ℝ) + 1 ≤ (⌊y + ε⌋ : ℝ) := by exact_mod_cast hfl
    have hcdf1 : cdf (angleMeasure μ) (Int.fract y) ≤ 1 := cdf_le_one _ _
    have hnn : 0 ≤ (angleMeasure μ).real (Set.Ico 0 (Int.fract (y + ε))) := measureReal_nonneg
    rw [circularCdf_apply]; linarith

private theorem truncLiftPlan_proj_cdf_eq
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν]
    (π₀ : Measure (ℝ × ℝ)) [IsProbabilityMeasure π₀]
    (proj : ℝ × ℝ → ℝ) (hproj : Measurable proj)
    (u : ℝ × ℝ → ℝ) (hu_meas : Measurable u) (hu_mem : ∀ᵐ p ∂π₀, u p ∈ Set.Ico (0 : ℝ) 1)
    (hu_law : π₀.map u = angleMeasure ν)
    (k : ℝ × ℝ → ℤ) (hk_meas : Measurable k) (hk_bd : ∀ᵐ p ∂π₀, (-1 : ℤ) ≤ k p ∧ k p ≤ 1)
    (heq : ∀ (j : ℕ) (p : ℝ × ℝ), proj (shiftMap j p) = u p + (k p : ℝ) + (j : ℝ))
    {N : ℕ} (hN : 2 ≤ N) {y : ℝ} (hy1 : 1 ≤ y) (hyN : y < (N : ℝ) - 1) :
    (N : ℝ) * cdf ((truncLiftPlan π₀ N).map proj) y =
      (⌊y⌋ : ℝ) + cdf (angleMeasure ν) (Int.fract y) + ∫ p, -(k p : ℝ) ∂π₀ := by
  have hNpos : 0 < N := by omega
  have _ : IsProbabilityMeasure (truncLiftPlan π₀ N) :=
    isProbabilityMeasure_truncLiftPlan π₀ hNpos
  rw [cdf_eq_real, Measure.real_def, Measure.map_apply hproj measurableSet_Iic, truncLiftPlan,
    smul_apply, measure_finset_sum_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hNpos.ne'), one_mul,
    ENNReal.toReal_sum (fun j _ ↦ measure_ne_top _ _)]
  have hterm : ∀ j ∈ Finset.range N,
      ((π₀.map (shiftMap j)) (proj ⁻¹' Set.Iic y)).toReal =
        π₀.real {p : ℝ × ℝ | u p + (k p : ℝ) + (j : ℝ) ≤ y} := fun j _ ↦ by
    rw [Measure.map_apply (measurable_shiftMap j) (hproj measurableSet_Iic), Measure.real_def]
    congr 2; ext p; simp [heq j p]
  rw [Finset.sum_congr rfl hterm]
  have hk_real : Measurable fun p : ℝ × ℝ ↦ (k p : ℝ) := measurable_from_top.comp hk_meas
  have hm_set : ∀ j : ℕ, MeasurableSet {p : ℝ × ℝ | u p + (k p : ℝ) + (j : ℝ) ≤ y} := fun j ↦
    measurableSet_le ((hu_meas.add hk_real).add measurable_const) measurable_const
  have hsum_eq : ∑ j ∈ Finset.range N, π₀.real {p : ℝ × ℝ | u p + (k p : ℝ) + (j : ℝ) ≤ y} =
      ∫ p, (∑ j ∈ Finset.range N, if u p + (k p : ℝ) + (j : ℝ) ≤ y then (1 : ℝ) else 0) ∂π₀ := by
    rw [integral_finsetSum _ (fun j _ ↦ Integrable.of_bound
      ((measurable_const.ite (hm_set j) measurable_const).aestronglyMeasurable) 1
      (.of_forall fun p ↦ by split_ifs <;> norm_num))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hid : (fun p : ℝ × ℝ ↦ if u p + (k p : ℝ) + (j : ℝ) ≤ y then (1 : ℝ) else 0) =
        Set.indicator {p : ℝ × ℝ | u p + (k p : ℝ) + (j : ℝ) ≤ y} (fun _ ↦ (1 : ℝ)) := by
      ext p; simp [Set.indicator]
    rw [hid, integral_indicator (hm_set j), setIntegral_const, smul_eq_mul, mul_one]
  rw [hsum_eq]
  have hint_ae : (fun p : ℝ × ℝ ↦
        ∑ j ∈ Finset.range N, if u p + (k p : ℝ) + (j : ℝ) ≤ y then (1 : ℝ) else 0) =ᵐ[π₀]
      fun p : ℝ × ℝ ↦
        ((⌊y⌋ : ℝ) + if u p ≤ Int.fract y then (1 : ℝ) else 0) + -(k p : ℝ) := by
    filter_upwards [hu_mem, hk_bd] with p hpu hpk
    exact sum_range_ind_shift_add_le hpu hpk hy1 hyN
  have hind_int : Integrable (fun p : ℝ × ℝ ↦ if u p ≤ Int.fract y then (1 : ℝ) else 0) π₀ :=
    Integrable.of_bound ((measurable_const.ite (measurableSet_le hu_meas measurable_const)
      measurable_const).aestronglyMeasurable) 1 (.of_forall fun p ↦ by split_ifs <;> norm_num)
  have hint2 : Integrable (fun p : ℝ × ℝ ↦ -(k p : ℝ)) π₀ := by
    refine Integrable.of_mem_Icc (-1) 1 hk_real.neg.aemeasurable ?_
    filter_upwards [hk_bd] with p hpk
    have hk1' : (-1 : ℝ) ≤ (k p : ℝ) := by exact_mod_cast hpk.1
    have hk2' : (k p : ℝ) ≤ 1 := by exact_mod_cast hpk.2
    exact ⟨by linarith, by linarith⟩
  have hind1 : Integrable
      (fun p : ℝ × ℝ ↦ (⌊y⌋ : ℝ) + if u p ≤ Int.fract y then (1 : ℝ) else 0) π₀ :=
    (integrable_const (⌊y⌋ : ℝ)).add hind_int
  rw [integral_congr_ae hint_ae, integral_add hind1 hint2,
    integral_add (integrable_const (⌊y⌋ : ℝ)) hind_int, integral_const, probReal_univ,
    one_smul]
  congr 2
  have hid : (fun p : ℝ × ℝ ↦ if u p ≤ Int.fract y then (1 : ℝ) else 0) =
      Set.indicator (u ⁻¹' Set.Iic (Int.fract y)) (fun _ ↦ (1 : ℝ)) := by
    ext p; simp [Set.indicator]
  rw [hid, integral_indicator (hu_meas measurableSet_Iic), setIntegral_const, smul_eq_mul,
    mul_one, Measure.real_def, ← Measure.map_apply hu_meas measurableSet_Iic, hu_law,
    ← Measure.real_def, ← cdf_eq_real]

private theorem truncLiftPlan_proj_quantile_ae
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν]
    (π₀ : Measure (ℝ × ℝ)) [IsProbabilityMeasure π₀]
    (proj : ℝ × ℝ → ℝ) (hproj : Measurable proj)
    (u : ℝ × ℝ → ℝ) (hu_meas : Measurable u) (hu_mem : ∀ᵐ p ∂π₀, u p ∈ Set.Ico (0 : ℝ) 1)
    (hu_law : π₀.map u = angleMeasure ν)
    (k : ℝ × ℝ → ℤ) (hk_meas : Measurable k) (hk_bd : ∀ᵐ p ∂π₀, (-1 : ℤ) ≤ k p ∧ k p ≤ 1)
    (heq : ∀ (j : ℕ) (p : ℝ × ℝ), proj (shiftMap j p) = u p + (k p : ℝ) + (j : ℝ))
    {N : ℕ} (hN : 7 ≤ N) :
    ((truncLiftPlan π₀ N).map proj).quantile =ᵐ[Measure.restrict volume
        (Set.Ioo (3 / (N : ℝ)) (1 - 3 / (N : ℝ)))]
      fun t ↦ circularQuantile ν ((N : ℝ) * t - ∫ p, -(k p : ℝ) ∂π₀) := by
  let νN : Measure ℝ := (truncLiftPlan π₀ N).map proj
  let α : ℝ := ∫ p, -(k p : ℝ) ∂π₀
  have hNpos : 0 < N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNpos' : (0 : ℝ) < N := by exact_mod_cast hNpos
  have _ : IsProbabilityMeasure (truncLiftPlan π₀ N) :=
    isProbabilityMeasure_truncLiftPlan π₀ hNpos
  have _ : IsProbabilityMeasure νN :=
    (Measure.isProbabilityMeasure_map_iff hproj.aemeasurable).mpr inferInstance
  have hα : |α| ≤ 1 := by
    have hk_int : Integrable (fun p : ℝ × ℝ ↦ -(k p : ℝ)) π₀ := by
      refine Integrable.of_mem_Icc (-1) 1 (measurable_from_top.comp hk_meas).neg.aemeasurable ?_
      filter_upwards [hk_bd] with p hp
      have h1 : (-1 : ℝ) ≤ (k p : ℝ) := by exact_mod_cast hp.1
      have h2 : (k p : ℝ) ≤ 1 := by exact_mod_cast hp.2
      exact ⟨by linarith, by linarith⟩
    calc |α| = ‖∫ p, -(k p : ℝ) ∂π₀‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ p, ‖-(k p : ℝ)‖ ∂π₀ := norm_integral_le_integral_norm _
      _ ≤ ∫ _, (1 : ℝ) ∂π₀ := integral_mono_ae hk_int.norm (integrable_const 1) (by
          filter_upwards [hk_bd] with p hp
          have h1 : (-1 : ℝ) ≤ (k p : ℝ) := by exact_mod_cast hp.1
          have h2 : (k p : ℝ) ≤ 1 := by exact_mod_cast hp.2
          rw [Real.norm_eq_abs, abs_neg, abs_le]; exact ⟨h1, h2⟩)
      _ = 1 := by simp
  have hα_lo : -1 ≤ α := (abs_le.mp hα).1; have hα_hi : α ≤ 1 := (abs_le.mp hα).2
  have hsub : Set.Ioo (3 / (N : ℝ)) (1 - 3 / (N : ℝ)) ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht ↦
    ⟨(by positivity : (0 : ℝ) < 3 / (N : ℝ)).trans ht.1,
      ht.2.trans (by linarith [show (0 : ℝ) < 3 / (N : ℝ) by positivity])⟩
  have hae_sub : νN.quantile =ᵐ[Measure.restrict volume
      (Set.Ioo (3 / (N : ℝ)) (1 - 3 / (N : ℝ)))] νN.upperQuantile :=
    (ae_mem_Ioo_quantile_eq_upperQuantile νN).filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
  filter_upwards [hae_sub, ae_restrict_mem measurableSet_Ioo] with t hqt ht
  rw [hqt]
  have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := hsub ht
  have hNt_lo : 3 < (N : ℝ) * t := (div_lt_iff₀' hNpos').mp ht.1
  have hNt_hi : (N : ℝ) * t < (N : ℝ) - 3 := by
    have hlt := mul_lt_mul_of_pos_left ht.2 hNpos'
    have heq' : (N : ℝ) * (1 - 3 / (N : ℝ)) = (N : ℝ) - 3 := by field_simp
    linarith
  let z : ℝ := (N : ℝ) * t - α
  have hz_lo : 2 < z := by dsimp [z]; linarith
  have hz_hi : z < (N : ℝ) - 2 := by dsimp [z]; linarith
  have hcdf_one_lt : cdf νN 1 < t := by
    have h1 := truncLiftPlan_proj_cdf_eq ν π₀ proj hproj u hu_meas hu_mem hu_law k hk_meas
      hk_bd heq hN2 (y := 1) le_rfl (by linarith)
    simp only [Int.floor_one, Int.cast_one, Int.fract_one] at h1
    have hle1 : cdf (angleMeasure ν) 0 ≤ 1 := cdf_le_one _ _
    exact lt_of_mul_lt_mul_left
      (by change (N : ℝ) * cdf νN 1 < (N : ℝ) * t; dsimp [α] at *; linarith) hNpos'.le
  have ht_lt_cdf_sub2 : t < cdf νN ((N : ℝ) - 2) := by
    have h2 := truncLiftPlan_proj_cdf_eq ν π₀ proj hproj u hu_meas hu_mem hu_law k hk_meas
      hk_bd heq hN2 (y := (N : ℝ) - 2) (by linarith) (by linarith)
    have hfl : (⌊(N : ℝ) - 2⌋ : ℝ) = (N : ℝ) - 2 := by
      rw [show (N : ℝ) - 2 = (((N - 2 : ℕ) : ℤ) : ℝ) by push_cast [Nat.cast_sub hN2]; ring,
        Int.floor_intCast]
    have hnn : 0 ≤ cdf (angleMeasure ν) (Int.fract ((N : ℝ) - 2)) := cdf_nonneg _ _
    exact lt_of_mul_lt_mul_left
      (by change (N : ℝ) * t < (N : ℝ) * cdf νN ((N : ℝ) - 2); dsimp [α] at *; linarith) hNpos'.le
  rw [Measure.upperQuantile_def, circularQuantile_apply]
  refine le_antisymm ?_ ?_
  · refine csInf_le_csInf (Measure.bddBelow_setOf_lt_cdf νN ht01.1)
      (nonempty_setOf_lt_circularCdf_local ν z) fun y hy ↦ ?_
    change z < circularCdf ν y at hy; change t < cdf νN y
    have hy1 : 1 < y := by
      by_contra hle; push Not at hle
      have hc : circularCdf ν y ≤ 1 := by simpa using monotone_circularCdf ν hle
      linarith
    rcases le_or_gt ((N : ℝ) - 2) y with hyN | hyN
    · exact ht_lt_cdf_sub2.trans_le (monotone_cdf νN hyN)
    · have hcdf_eq := truncLiftPlan_proj_cdf_eq ν π₀ proj hproj u hu_meas hu_mem hu_law k hk_meas
        hk_bd heq hN2 hy1.le (by linarith)
      have hle_m : (angleMeasure ν).real (Set.Ico 0 (Int.fract y)) ≤
          cdf (angleMeasure ν) (Int.fract y) := by
        rw [cdf_eq_real]; exact measureReal_mono fun _ hq ↦ hq.2.le
      have hcirc_le : circularCdf ν y + α ≤ (N : ℝ) * cdf νN y := by
        change circularCdf ν y + α ≤ (N : ℝ) * cdf ((truncLiftPlan π₀ N).map proj) y
        rw [hcdf_eq, circularCdf_apply]; linarith
      exact lt_of_mul_lt_mul_left (by dsimp [z] at hy; linarith) hNpos'.le
  · refine le_csInf (Measure.nonempty_setOf_lt_cdf νN ht01.2) fun y hy ↦
      le_of_forall_pos_le_add fun ε hε ↦ csInf_le (bddBelow_setOf_lt_circularCdf_local ν z) ?_
    change t < cdf νN y at hy; change z < circularCdf ν (y + ε)
    have hy1 : 1 < y := by
      by_contra hle; push Not at hle
      exact absurd (hy.trans_le (monotone_cdf νN hle)) (not_lt_of_ge hcdf_one_lt.le)
    rcases le_or_gt ((N : ℝ) - 2) (y + ε) with hyN | hyN
    · have hval : circularCdf ν ((N : ℝ) - 2) = (N : ℝ) - 2 := by
        rw [show (N : ℝ) - 2 = (((N - 2 : ℕ) : ℤ) : ℝ) by push_cast [Nat.cast_sub hN2]; ring]
        simpa using circularCdf_add_int ν 0 (N - 2 : ℕ)
      exact hz_hi.trans_le (hval.symm.trans_le (monotone_circularCdf ν hyN))
    · have hcdf_eq := truncLiftPlan_proj_cdf_eq ν π₀ proj hproj u hu_meas hu_mem hu_law k hk_meas
        hk_bd heq hN2 hy1.le (by linarith)
      have hNt_lt : (N : ℝ) * t < (N : ℝ) * cdf νN y := mul_lt_mul_of_pos_left hy hNpos'
      change (N : ℝ) * t < (N : ℝ) * cdf ((truncLiftPlan π₀ N).map proj) y at hNt_lt
      rw [hcdf_eq] at hNt_lt
      have hle := floor_add_cdf_angleMeasure_le_circularCdf_add ν y hε
      dsimp [z, α] at *; linarith

private theorem intervalIntegral_periodic_one_add_nat {g : ℝ → ℝ}
    (hper : Function.Periodic g 1) (hint : ∀ a b : ℝ, IntervalIntegrable g volume a b)
    (a : ℝ) (k : ℕ) :
    ∫ u in a..(a + (k : ℝ)), g u = (k : ℝ) * ∫ u in (0 : ℝ)..1, g u := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint a (a + m)) (hint (a + m) (a + m + 1)),
      ih, hper.intervalIntegral_add_eq (a + m) 0, zero_add]
    ring

/-- Equivalence of the coupling and quantile-shift formulations (`eq:cot2`) of Circular Optimal
Transport for any nonnegative convex nondecreasing cost function `h` on `[0, ∞)`. -/
theorem cotCouplingCost_eq_cotShiftCost
    (h : ℝ → ℝ) (hconv : ConvexOn ℝ (Set.Ici 0) h) (hmono : MonotoneOn h (Set.Ici 0))
    (h0 : 0 ≤ h 0)
    (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    cotCouplingCost h μ ν = cotShiftCost h μ ν := by
  refine le_antisymm (cotCouplingCost_le_cotShiftCost hconv hmono h0 μ ν) ?_
  rw [cotCouplingCost_def]
  refine le_csInf ⟨_, μ.prod ν, TauCeti.isCoupling_prod μ ν, rfl⟩ ?_
  rintro _ ⟨γ, hγ, rfl⟩; have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  let π₀ : Measure (ℝ × ℝ) := γ.map fun q ↦ (angleParam q.1, angleParam q.2)
  have hπ₀_meas : Measurable (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ (angleParam q.1, angleParam q.2)) :=
    (measurable_angleParam.comp measurable_fst).prodMk (measurable_angleParam.comp measurable_snd)
  have _ : IsProbabilityMeasure π₀ :=
    (Measure.isProbabilityMeasure_map_iff hπ₀_meas.aemeasurable).mpr inferInstance
  have hfst : π₀.fst = angleMeasure μ := by
    rw [Measure.fst, Measure.map_map measurable_fst hπ₀_meas]
    change γ.map (angleParam ∘ Prod.fst) = angleMeasure μ
    rw [← Measure.map_map measurable_angleParam measurable_fst, ← Measure.fst, hγ.fst_eq,
      angleMeasure_def]
  have hsnd : π₀.snd = angleMeasure ν := by
    rw [Measure.snd, Measure.map_map measurable_snd hπ₀_meas]
    change γ.map (angleParam ∘ Prod.snd) = angleMeasure ν
    rw [← Measure.map_map measurable_angleParam measurable_snd, ← Measure.snd, hγ.snd_eq,
      angleMeasure_def]
  have hπ₀ : ∀ᵐ p ∂π₀, p.1 ∈ Set.Ico (0 : ℝ) 1 ∧ p.2 ∈ Set.Ico (0 : ℝ) 1 :=
    (ae_map_iff hπ₀_meas.aemeasurable (measurableSet_Ico.prod measurableSet_Ico)).mpr
      (.of_forall fun q ↦ ⟨angleParam_mem_Ico q.1, angleParam_mem_Ico q.2⟩)
  let α₀ : ℝ := ∫ p : ℝ × ℝ, -(round (p.1 - p.2) : ℝ) ∂π₀
  let g : ℝ → ℝ := fun u ↦ h |circularQuantile μ u - circularQuantile ν (u - α₀)|
  have hg_per : Function.Periodic g 1 := fun u ↦ by
    dsimp [g]
    rw [show circularQuantile μ (u + 1) = circularQuantile μ u + 1 by
        simpa using circularQuantile_add_int μ u 1,
      show circularQuantile ν (u + 1 - α₀) = circularQuantile ν (u - α₀) + 1 by
        rw [show u + 1 - α₀ = (u - α₀) + (1 : ℤ) by push_cast; ring]
        simpa using circularQuantile_add_int ν (u - α₀) 1]
    ring_nf
  have hint_g : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦
    (intervalIntegrable_iff (f := g) (μ := volume) (a := a) (b := b)).mpr
      (integrableOn_cotShift_integrand hconv hmono h0 μ ν α₀ (by simp [Set.uIoc]))
  let I : ℝ := ∫ u in Set.Ioo (0 : ℝ) 1, g u
  have hI_ge : cotShiftCost h μ ν ≤ I := by
    rw [cotShiftCost_def]; refine csInf_le ⟨0, ?_⟩ ⟨α₀, rfl⟩; rintro _ ⟨α, rfl⟩
    exact integral_nonneg fun _ ↦ h0.trans (hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
      (abs_nonneg _) (abs_nonneg _))
  have hN_bound : ∀ N : ℕ, 7 ≤ N → (1 - 6 / (N : ℝ)) * cotShiftCost h μ ν ≤
      ∫ q, h (dist (unitCircleHomeomorph.symm q.1) (unitCircleHomeomorph.symm q.2)) ∂γ := by
    intro N hN; have hNpos : 0 < N := by omega
    have hNpos' : (0 : ℝ) < N := by exact_mod_cast hNpos
    let ρN : Measure (ℝ × ℝ) := truncLiftPlan π₀ N
    have _ : IsProbabilityMeasure ρN := isProbabilityMeasure_truncLiftPlan π₀ hNpos
    have _ : IsProbabilityMeasure ρN.fst :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
    have _ : IsProbabilityMeasure ρN.snd :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
    have hmem := truncLiftPlan_ae_mem π₀ hπ₀ (N := N)
    have hsupp1 : ∀ᵐ x ∂ρN.fst, x ∈ Set.Icc (-(N + 1 : ℝ)) (N + 1) :=
      (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).mpr
        (hmem.mono fun z hz ↦ ⟨by linarith [hz.1.1], hz.1.2⟩)
    have hsupp2 : ∀ᵐ y ∂ρN.snd, y ∈ Set.Icc (-(N + 1 : ℝ)) (N + 1) :=
      (ae_map_iff measurable_snd.aemeasurable measurableSet_Icc).mpr
        (hmem.mono fun z hz ↦ ⟨by linarith [hz.2.1], hz.2.2⟩)
    have hrearr := setIntegral_quantile_sub_le_integral_coupling hconv hmono h0
      (⟨rfl, rfl⟩ : TauCeti.IsCoupling ρN ρN.fst ρN.snd)
      (by positivity : (0 : ℝ) < (N : ℝ) + 1) hsupp1 hsupp2
    let J : Set ℝ := Set.Ioo (3 / (N : ℝ)) (1 - 3 / (N : ℝ))
    have hJ_sub : J ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht ↦
      ⟨(by positivity : (0 : ℝ) < 3 / (N : ℝ)).trans ht.1,
        ht.2.trans (by linarith [show (0 : ℝ) < 3 / (N : ℝ) by positivity])⟩
    have hint_J : IntegrableOn (fun t ↦ h |ρN.fst.quantile t - ρN.snd.quantile t|)
        (Set.Ioo (0 : ℝ) 1) volume := by
      refine IntegrableOn.of_bound measure_Ioo_lt_top (measurable_comp_of_convexOn_monotoneOn
        hconv hmono (continuous_abs.measurable.comp ((Measure.measurable_quantile ρN.fst).sub
          (Measure.measurable_quantile ρN.snd))) fun _ ↦ abs_nonneg _).aestronglyMeasurable
        (h (2 * ((N : ℝ) + 1))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hq1 := Set.OrdConnected.quantile_mem Set.ordConnected_Icc hsupp1 ht.1 ht.2
      have hq2 := Set.OrdConnected.quantile_mem Set.ordConnected_Icc hsupp2 ht.1 ht.2
      rw [Real.norm_eq_abs, abs_of_nonneg (h0.trans (hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
        (abs_nonneg _) (abs_nonneg _)))]
      refine hmono (abs_nonneg _) (Set.mem_Ici.mpr (by positivity)) ?_
      rw [abs_le]; constructor <;> linarith [hq1.1, hq1.2, hq2.1, hq2.2]
    have hmono_set : ∫ t in J, h |ρN.fst.quantile t - ρN.snd.quantile t| ≤
        ∫ t in Set.Ioo (0 : ℝ) 1, h |ρN.fst.quantile t - ρN.snd.quantile t| :=
      setIntegral_mono_set hint_J (.of_forall fun _ ↦
        h0.trans (hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (abs_nonneg _) (abs_nonneg _)))
        hJ_sub.eventuallySubset
    have hfst_ae := truncLiftPlan_proj_quantile_ae μ π₀ Prod.fst measurable_fst Prod.fst
      measurable_fst (hπ₀.mono fun _ hp ↦ hp.1) hfst (fun _ ↦ 0) measurable_const
      (.of_forall fun _ ↦ ⟨by norm_num, by norm_num⟩) (fun j p ↦ by simp [shiftMap]) hN
    have hsnd_ae := truncLiftPlan_proj_quantile_ae ν π₀ Prod.snd measurable_snd Prod.snd
      measurable_snd (hπ₀.mono fun _ hp ↦ hp.2) hsnd (fun p ↦ round (p.1 - p.2))
      measurable_round_sub_int (hπ₀.mono fun _ hp ↦ kShift_mem_Icc hp.1 hp.2)
      (fun j p ↦ by simp [shiftMap]) hN
    have hcongr : ∫ t in J, h |ρN.fst.quantile t - ρN.snd.quantile t| =
        ∫ t in J, g ((N : ℝ) * t) := by
      refine integral_congr_ae ?_
      filter_upwards [hfst_ae, hsnd_ae] with t ht1 ht2
      have ht1' : ρN.fst.quantile t = circularQuantile μ ((N : ℝ) * t) := by
        simpa [ρN, Measure.fst] using ht1
      have ht2' : ρN.snd.quantile t = circularQuantile ν ((N : ℝ) * t - α₀) := by
        simpa [ρN, Measure.snd, α₀] using ht2
      dsimp [g]; rw [ht1', ht2']
    have hN7 : (7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hab : 3 / (N : ℝ) ≤ 1 - 3 / (N : ℝ) := by
      rw [le_sub_iff_add_le, ← two_mul, show 2 * (3 / (N : ℝ)) = 6 / (N : ℝ) by ring,
        div_le_one hNpos']; linarith
    have hcov : ∫ t in J, g ((N : ℝ) * t) = (1 - 6 / (N : ℝ)) * I := by
      have h6 : 6 ≤ N := by omega
      dsimp [J]
      rw [← restrict_Ioc_eq_Ioo, ← intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_comp_mul_left g hNpos'.ne', smul_eq_mul,
        show (N : ℝ) * (3 / (N : ℝ)) = 3 by field_simp,
        show (N : ℝ) * (1 - 3 / (N : ℝ)) = 3 + ((N - 6 : ℕ) : ℝ) by
          push_cast [Nat.cast_sub h6]; field_simp; ring,
        intervalIntegral_periodic_one_add_nat hg_per hint_g 3 (N - 6),
        intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_eq_Ioo]
      change (N : ℝ)⁻¹ * (((N - 6 : ℕ) : ℝ) * I) = (1 - 6 / (N : ℝ)) * I
      push_cast [Nat.cast_sub h6]; field_simp
    calc (1 - 6 / (N : ℝ)) * cotShiftCost h μ ν
        ≤ (1 - 6 / (N : ℝ)) * I := mul_le_mul_of_nonneg_left hI_ge
          (by rw [sub_nonneg, div_le_one hNpos']; linarith)
      _ = ∫ t in J, g ((N : ℝ) * t) := hcov.symm
      _ = ∫ t in J, h |ρN.fst.quantile t - ρN.snd.quantile t| := hcongr.symm
      _ ≤ ∫ t in Set.Ioo (0 : ℝ) 1, h |ρN.fst.quantile t - ρN.snd.quantile t| := hmono_set
      _ ≤ ∫ q, h (dist (unitCircleHomeomorph.symm q.1) (unitCircleHomeomorph.symm q.2)) ∂γ :=
        hrearr.trans_eq (integral_truncLiftPlan hconv hmono μ ν hγ hNpos)
  refine le_of_tendsto ?_ (Filter.eventually_atTop.mpr ⟨7, hN_bound⟩)
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (6 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).mul_const
    (cotShiftCost h μ ν)

/-- Specialization of `cotCouplingCost_eq_cotShiftCost` to globally convex monotone `h`. -/
theorem cotCouplingCost_eq_cotShiftCost_of_convexOn_univ
    (h : ℝ → ℝ) (hconv : ConvexOn ℝ Set.univ h) (hmono : Monotone h) (h0 : 0 ≤ h 0)
    (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    cotCouplingCost h μ ν = cotShiftCost h μ ν :=
  cotCouplingCost_eq_cotShiftCost h (hconv.subset (Set.subset_univ _) (convex_Ici (0 : ℝ)))
    (hmono.monotoneOn _) h0 μ ν

/-! ## 2. Metricity of `COT_p^{1/p}` for `1 ≤ p < ∞` -/

private theorem convexOn_abs_rpow_Ici {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ |t| ^ p) :=
  (convexOn_rpow hp).congr fun _ hx ↦ by rw [abs_of_nonneg hx]

private theorem monotoneOn_abs_rpow_Ici {p : ℝ} (hp : 1 ≤ p) :
    MonotoneOn (fun t : ℝ ↦ |t| ^ p) (Set.Ici 0) :=
  (Real.monotoneOn_rpow_Ici_of_exponent_nonneg (by linarith)).congr fun _ hx ↦ by
    rw [abs_of_nonneg hx]

private theorem cotDist_wassersteinEDist_ne_top (p : ℝ)
    (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (μ.map unitCircleHomeomorph.symm) (ν.map unitCircleHomeomorph.symm) ≠ ∞ :=
  (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    continuous_edist.measurable
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : UnitAddCircle)
      isCompact_univ.isBounded (.of_forall fun _ ↦ Set.mem_univ _))).mp
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : UnitAddCircle)
      isCompact_univ.isBounded (.of_forall fun _ ↦ Set.mem_univ _))

/-- Power identity `COT_p(μ, ν) = cotCouplingCost (|·| ^ p) μ ν` for `1 ≤ p < ∞`. -/
theorem cotDist_rpow_eq_cotCouplingCost {p : ℝ} (hp : 1 ≤ p)
    (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    cotDist p μ ν ^ p = cotCouplingCost (fun t ↦ |t| ^ p) μ ν := by
  have hp0 : 0 < p := by linarith
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hq_top : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_toReal : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hd : Measurable fun z : UnitAddCircle × UnitAddCircle ↦ edist z.1 z.2 :=
    continuous_edist.measurable
  let e := unitCircleHomeomorph.symm.toMeasurableEquiv
  have heq_w : cotDist p μ ν ^ p =
      (TauCeti.transportCost (fun z : UnitAddCircle × UnitAddCircle ↦ edist z.1 z.2 ^ p)
        (μ.map e) (ν.map e)).toReal := by
    rw [cotDist_def, ENNReal.toReal_rpow]
    change (TauCeti.wassersteinEDist q (μ.map e) (ν.map e) ^ p).toReal = _
    rw [← hq_toReal, TauCeti.wassersteinEDist_rpow_eq_transportCost hd hq0 hq_top, hq_toReal]
  rw [heq_w, ← TauCeti.transportCost_comp_prodMap e e μ ν]
  let c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ≥0∞ :=
    fun q ↦ edist (unitCircleHomeomorph.symm q.1) (unitCircleHomeomorph.symm q.2) ^ p
  have hc_int : ∀ {γ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)}, TauCeti.IsCoupling γ μ ν →
      ∫⁻ q, c q ∂γ = ENNReal.ofReal
        (∫ q, |dist (unitCircleHomeomorph.symm q.1) (unitCircleHomeomorph.symm q.2)| ^ p ∂γ) := by
    intro γ hγ; have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
    have hint : Integrable (fun q ↦
        |dist (unitCircleHomeomorph.symm q.1) (unitCircleHomeomorph.symm q.2)| ^ p) γ := by
      simpa only [abs_of_nonneg dist_nonneg] using
        integrable_cotCoupling_cost (convexOn_abs_rpow_Ici hp) (monotoneOn_abs_rpow_Ici hp) γ
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun _ ↦ rpow_nonneg (abs_nonneg _) _)]
    refine lintegral_congr fun q ↦ ?_
    dsimp [c]
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp0.le, abs_of_nonneg dist_nonneg]
  have hC_ne_top : TauCeti.transportCost c μ ν ≠ ∞ :=
    ne_top_of_le_ne_top
      (by rw [hc_int (TauCeti.isCoupling_prod μ ν)]; exact ENNReal.ofReal_ne_top)
      (TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_prod μ ν) c)
  have hcot_nn : 0 ≤ cotCouplingCost (fun t ↦ |t| ^ p) μ ν := by
    rw [cotCouplingCost_def]; refine le_csInf ⟨_, μ.prod ν, TauCeti.isCoupling_prod μ ν, rfl⟩ ?_
    rintro _ ⟨γ, _, rfl⟩; exact integral_nonneg fun _ ↦ rpow_nonneg (abs_nonneg _) _
  refine le_antisymm ?_ ?_
  · rw [cotCouplingCost_def]; refine le_csInf ⟨_, μ.prod ν, TauCeti.isCoupling_prod μ ν, rfl⟩ ?_
    rintro _ ⟨γ, hγ, rfl⟩
    refine ENNReal.toReal_le_of_le_ofReal
      (integral_nonneg fun _ ↦ rpow_nonneg (abs_nonneg _) _) ?_
    exact (TauCeti.transportCost_le_lintegral hγ c).trans_eq (hc_int hγ)
  · have hle_ofReal : ENNReal.ofReal (cotCouplingCost (fun t ↦ |t| ^ p) μ ν) ≤
        TauCeti.transportCost c μ ν := by
      refine TauCeti.le_transportCost fun γ hγ ↦ ?_
      rw [hc_int hγ]; refine ENNReal.ofReal_le_ofReal ?_; rw [cotCouplingCost_def]
      exact csInf_le (bddBelow_cotCouplingCost (convexOn_abs_rpow_Ici hp)
        (monotoneOn_abs_rpow_Ici hp) μ ν) ⟨γ, hγ, rfl⟩
    exact (ENNReal.toReal_ofReal hcot_nn).symm.trans_le (ENNReal.toReal_mono hC_ne_top hle_ofReal)

/-- Quantile-shift power identity `COT_p(μ, ν) = cotShiftCost (|·| ^ p) μ ν` for `1 ≤ p < ∞`. -/
theorem cotDist_rpow_eq_cotShiftCost {p : ℝ} (hp : 1 ≤ p)
    (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    cotDist p μ ν ^ p = cotShiftCost (fun t ↦ |t| ^ p) μ ν :=
  (cotDist_rpow_eq_cotCouplingCost hp μ ν).trans (cotCouplingCost_eq_cotShiftCost
    (fun t ↦ |t| ^ p) (convexOn_abs_rpow_Ici hp) (monotoneOn_abs_rpow_Ici hp)
    (rpow_nonneg (abs_nonneg 0) _) μ ν)

/-- Nonnegativity of `cotDist`. -/
theorem cotDist_nonneg (p : ℝ)
    (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    0 ≤ cotDist p μ ν := by rw [cotDist_def]; exact ENNReal.toReal_nonneg

/-- Coupling root identity `cotDist p μ ν = cotCouplingCost (|·| ^ p) μ ν ^ (1 / p)`. -/
theorem cotDist_eq_cotCouplingCost_rpow {p : ℝ} (hp : 1 ≤ p)
    (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    cotDist p μ ν = cotCouplingCost (fun t ↦ |t| ^ p) μ ν ^ (1 / p) := by
  rw [← cotDist_rpow_eq_cotCouplingCost hp μ ν, ← Real.rpow_mul (cotDist_nonneg p μ ν),
    mul_one_div_cancel (by linarith), Real.rpow_one]

/-- Quantile-shift root identity `cotDist p μ ν = cotShiftCost (|·| ^ p) μ ν ^ (1 / p)`. -/
theorem cotDist_eq_cotShiftCost_rpow {p : ℝ} (hp : 1 ≤ p)
    (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    cotDist p μ ν = cotShiftCost (fun t ↦ |t| ^ p) μ ν ^ (1 / p) := by
  rw [← cotDist_rpow_eq_cotShiftCost hp μ ν, ← Real.rpow_mul (cotDist_nonneg p μ ν),
    mul_one_div_cancel (by linarith), Real.rpow_one]

/-- Reflexivity `cotDist p μ μ = 0`. -/
theorem cotDist_self (p : ℝ)
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    cotDist p μ μ = 0 := by rw [cotDist_def, TauCeti.wassersteinEDist_self, ENNReal.toReal_zero]

/-- Symmetry `cotDist p μ ν = cotDist p ν μ`. -/
theorem cotDist_comm (p : ℝ)
    (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    cotDist p μ ν = cotDist p ν μ := by
  rw [cotDist_def, cotDist_def, TauCeti.wassersteinEDist_comm continuous_edist.measurable]

/-- Triangle inequality for `cotDist p` when `1 ≤ p < ∞`. -/
theorem cotDist_triangle {p : ℝ} (hp : 1 ≤ p)
    (μ ν η : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure η] :
    cotDist p μ η ≤ cotDist p μ ν + cotDist p ν η := by
  have hfin12 := cotDist_wassersteinEDist_ne_top p μ ν
  have hfin23 := cotDist_wassersteinEDist_ne_top p ν η
  rw [cotDist_def, cotDist_def, cotDist_def]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin12, hfin23⟩)
    (TauCeti.wassersteinEDist_triangle continuous_edist.measurable (ENNReal.one_le_ofReal.mpr hp)
      (μ.map unitCircleHomeomorph.symm) (ν.map unitCircleHomeomorph.symm)
      (η.map unitCircleHomeomorph.symm))).trans_eq (ENNReal.toReal_add hfin12 hfin23)

/-- Identity of indiscernibles `cotDist p μ ν = 0 ↔ μ = ν` for `1 ≤ p < ∞`. -/
theorem cotDist_eq_zero_iff {p : ℝ} (hp : 1 ≤ p)
    (μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    cotDist p μ ν = 0 ↔ μ = ν := by
  rw [cotDist_def, ENNReal.toReal_eq_zero_iff,
    or_iff_left (cotDist_wassersteinEDist_ne_top p μ ν),
    TauCeti.wassersteinEDist_eq_zero_iff (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      ENNReal.ofReal_ne_top]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hmap := congrArg (Measure.map unitCircleHomeomorph) h
  rwa [Measure.map_map unitCircleHomeomorph.measurable unitCircleHomeomorph.symm.measurable,
    Measure.map_map unitCircleHomeomorph.measurable unitCircleHomeomorph.symm.measurable,
    Homeomorph.self_comp_symm, Measure.map_id, Measure.map_id] at hmap

/-- Borel probability measures on `𝕊¹` with the metric `COT_p^{1/p}` (`1 ≤ p < ∞`). -/
@[ext]
structure CircularCOTSpace (p : ℝ) (hp : 1 ≤ p) where
  /-- Underlying Borel probability measure on the unit circle `𝕊¹`. -/
  toProbabilityMeasure : ProbabilityMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)

/-- Inhabited instance on `CircularCOTSpace` witnessed by `Unif(𝕊¹)`. -/
noncomputable instance instInhabitedCircularCOTSpace (p : ℝ) (hp : 1 ≤ p) :
    Inhabited (CircularCOTSpace p hp) :=
  ⟨⟨⟨TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)), inferInstance⟩⟩⟩

/-- `MetricSpace` structure on `CircularCOTSpace p hp` (`1 ≤ p < ∞`) induced by `cotDist p`. -/
noncomputable instance instMetricSpaceCircularCOTSpace (p : ℝ) (hp : 1 ≤ p) :
    MetricSpace (CircularCOTSpace p hp) where
  dist μ ν :=
    cotDist p (μ.toProbabilityMeasure : Measure _) (ν.toProbabilityMeasure : Measure _)
  dist_self μ := cotDist_self p _
  dist_comm μ ν := cotDist_comm p _ _
  dist_triangle μ ν η := cotDist_triangle hp _ _ _
  eq_of_dist_eq_zero {μ ν} h := by
    ext1
    exact ProbabilityMeasure.toMeasure_injective
      ((cotDist_eq_zero_iff hp
        (μ.toProbabilityMeasure : Measure _) (ν.toProbabilityMeasure : Measure _)).mp h)

/-- Definitional formula for the metric on `CircularCOTSpace`. -/
@[simp, grind =]
theorem dist_circularCOTSpace_apply {p : ℝ} {hp : 1 ≤ p} (μ ν : CircularCOTSpace p hp) :
    dist μ ν =
      cotDist p (μ.toProbabilityMeasure : Measure _) (ν.toProbabilityMeasure : Measure _) := rfl

/-! ## 3. Quadratic Uniform-Reference `COT_2` Minimizer and `LCOT_2` Bridge -/

/-- The circular CDF of the uniform measure on `𝕊¹` is the identity function `x ↦ x` on `ℝ`. -/
theorem circularCdf_uniformSphereMeasure (x : ℝ) :
    circularCdf (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) x = x := by
  let μ₀ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))
  have hfr : Int.fract x ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  have h0 : circularCdf μ₀ (Int.fract x) = Int.fract x := by
    rw [circularCdf_of_mem_Ico μ₀ hfr, angleMeasure_def, map_angleParam_uniformSphereMeasure,
      Measure.real_def, Measure.restrict_apply measurableSet_Ico, Set.Ico_inter_Ico,
      max_self, min_eq_left hfr.2.le, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal (Int.fract_nonneg x)]
  conv_lhs => rw [← Int.fract_add_floor x, circularCdf_add_int]
  rw [h0, Int.fract_add_floor]

/-- The circular quantile of `Unif(𝕊¹)` is the identity `u ↦ u` on `ℝ`. -/
theorem circularQuantile_uniformSphereMeasure (u : ℝ) :
    circularQuantile (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) u =
      u := by
  rw [circularQuantile_apply]; simp_rw [circularCdf_uniformSphereMeasure]; exact csInf_Ioi

/-- The circular expectation of the uniform measure on `𝕊¹` equals `1 / 2`. -/
theorem circularMean_uniformSphereMeasure :
    circularMean (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) =
      1 / 2 := by
  rw [← setIntegral_circularQuantile_Ioo_eq_circularMean
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))]
  simp_rw [circularQuantile_uniformSphereMeasure]
  rw [← restrict_Ioc_eq_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

/-- Characterization of the unique global minimizer `α = circularMean ν - 1 / 2` in the
quadratic quantile-shift formulation against `Unif(𝕊¹)`. -/
theorem cotShiftCost_sq_uniformSphereMeasure_minimizer_iff
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν]
    (α : ℝ) :
    (∫ x in Set.Ioo (0 : ℝ) 1,
      |circularQuantile (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) x -
        circularQuantile ν (x - α)| ^ 2) =
      cotShiftCost (fun t ↦ |t| ^ 2)
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ν ↔
      α = circularMean ν - 1 / 2 := by
  have hobj : ∀ β : ℝ,
      (∫ x in Set.Ioo (0 : ℝ) 1,
        |circularQuantile (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))
          x - circularQuantile ν (x - β)| ^ 2) =
        ∫ x in Set.Ioo (0 : ℝ) 1, (x - circularQuantile ν (x - β)) ^ 2 := fun β ↦
    integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [circularQuantile_uniformSphereMeasure, sq_abs])
  have hmin : ∀ β : ℝ,
      (∫ x in Set.Ioo (0 : ℝ) 1, (x - circularQuantile ν (x - (circularMean ν - 1 / 2))) ^ 2) ≤
        ∫ x in Set.Ioo (0 : ℝ) 1, (x - circularQuantile ν (x - β)) ^ 2 := fun β ↦ by
    rw [integral_sq_sub_circularQuantile_shift_eq ν (circularMean ν - 1 / 2),
      integral_sq_sub_circularQuantile_shift_eq ν β]
    have hsq : (2 * β * (1 / 2 - circularMean ν) + β ^ 2) -
        (2 * (circularMean ν - 1 / 2) * (1 / 2 - circularMean ν) +
          (circularMean ν - 1 / 2) ^ 2) = (β - (circularMean ν - 1 / 2)) ^ 2 := by ring
    linarith [sq_nonneg (β - (circularMean ν - 1 / 2))]
  have hcot : cotShiftCost (fun t ↦ |t| ^ 2)
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ν =
      ∫ x in Set.Ioo (0 : ℝ) 1, (x - circularQuantile ν (x - (circularMean ν - 1 / 2))) ^ 2 := by
    rw [cotShiftCost_def]; simp_rw [abs_abs, hobj]
    refine le_antisymm ?_ (le_csInf (Set.range_nonempty _) fun _ ⟨β, hβ⟩ ↦ hβ ▸ hmin β)
    refine csInf_le ⟨0, ?_⟩ ⟨circularMean ν - 1 / 2, rfl⟩
    rintro _ ⟨β, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _
  rw [hobj α, hcot]
  exact ⟨fun heq ↦ (antipodal_shift_minimizer_iff ν α).mp heq.le, fun h ↦ by subst h; rfl⟩

/-- Evaluation of `cotShiftCost (|·| ^ 2) μ₀ ν` at `circularMean ν - 1 / 2`. -/
theorem cotShiftCost_sq_uniformSphereMeasure
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν] :
    cotShiftCost (fun t ↦ |t| ^ 2)
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ν =
      ∫ x in Set.Ioo (0 : ℝ) 1,
        (x - circularQuantile ν (x - (circularMean ν - 1 / 2))) ^ 2 := by
  have h :=
    (cotShiftCost_sq_uniformSphereMeasure_minimizer_iff ν (circularMean ν - 1 / 2)).mpr rfl
  rw [← h]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [circularQuantile_uniformSphereMeasure, sq_abs])

/-- Evaluation of `cotCouplingCost (|·| ^ 2) μ₀ ν` at `circularMean ν - 1 / 2`. -/
theorem cotCouplingCost_sq_uniformSphereMeasure
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν] :
    cotCouplingCost (fun t ↦ |t| ^ 2)
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ν =
      ∫ x in Set.Ioo (0 : ℝ) 1,
        (x - circularQuantile ν (x - (circularMean ν - 1 / 2))) ^ 2 := by
  have heq : (fun t : ℝ ↦ |t| ^ (2 : ℕ)) = fun t : ℝ ↦ |t| ^ (2 : ℝ) :=
    funext fun t ↦ (Real.rpow_natCast _ 2).symm
  rw [heq, cotCouplingCost_eq_cotShiftCost _ (convexOn_abs_rpow_Ici (by norm_num))
    (monotoneOn_abs_rpow_Ici (by norm_num)) (rpow_nonneg (abs_nonneg 0) _) _ ν, ← heq]
  exact cotShiftCost_sq_uniformSphereMeasure ν

/-- Sharp `1 / 2` bound on the antipodal quantile residual for every `t : ℝ`. -/
theorem abs_sub_circularQuantile_antipodal_le_half
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν]
    (t : ℝ) :
    |t - circularQuantile ν (t - (circularMean ν - 1 / 2))| ≤ 1 / 2 := by
  let f : ℝ → ℝ := circularQuantile ν
  let z : ℝ := t - (circularMean ν - 1 / 2); let u : ℝ := Int.fract z
  have hu : u ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg z, Int.fract_lt_one z⟩
  have hb_Ico : ∀ y ∈ Set.Ico (0 : ℝ) 1, 0 ≤ f y ∧ f y ≤ 1 := fun y hy ↦ by
    have hb := floor_le_circularQuantile_and_le_floor_add_one ν y
    rw [Int.floor_eq_zero_iff.mpr hy] at hb; simpa [f] using hb
  have hfu := hb_Ico u hu
  have hz_eq : f z - z = f u - u := by
    conv_lhs => rw [← Int.fract_add_floor z]
    dsimp [f, u]; rw [circularQuantile_add_int]; ring
  have hconst : IntegrableOn (fun _ : ℝ ↦ f u) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have h1c : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hf_int : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume := by
    refine IntegrableOn.of_bound measure_Ioo_lt_top
      (measurable_circularQuantile ν).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hby := hb_Ico y ⟨hy.1.le, hy.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg hby.1]; exact hby.2
  have hle1 : ∫ y in Set.Ioo (0 : ℝ) 1,
      (f u - Set.indicator (Set.Iio u) (fun _ ↦ (1 : ℝ)) y) ≤
      ∫ y in Set.Ioo (0 : ℝ) 1, f y := by
    refine integral_mono_ae (hconst.sub (h1c.indicator measurableSet_Iio)) hf_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hby := hb_Ico y ⟨hy.1.le, hy.2⟩
    simp only [Set.indicator_apply, Set.mem_Iio]; split_ifs with hlt
    · linarith [hby.1, hfu.2]
    · simpa using monotone_circularQuantile ν (not_lt.mp hlt)
  have hle2 : ∫ y in Set.Ioo (0 : ℝ) 1, f y ≤
      ∫ y in Set.Ioo (0 : ℝ) 1, (f u + Set.indicator (Set.Ioi u) (fun _ ↦ (1 : ℝ)) y) := by
    refine integral_mono_ae hf_int (hconst.add (h1c.indicator measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hby := hb_Ico y ⟨hy.1.le, hy.2⟩
    simp only [Set.indicator_apply, Set.mem_Ioi]; split_ifs with hlt
    · linarith [hby.2, hfu.1]
    · simpa using monotone_circularQuantile ν (not_lt.mp hlt)
  have hI1 : ∫ y in Set.Ioo (0 : ℝ) 1,
      (f u - Set.indicator (Set.Iio u) (fun _ ↦ (1 : ℝ)) y) = f u - u := by
    rw [integral_sub hconst (h1c.indicator measurableSet_Iio), setIntegral_const,
      Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num), sub_zero, one_smul,
      setIntegral_indicator measurableSet_Iio, setIntegral_const, Measure.real_def,
      show Set.Ioo (0 : ℝ) 1 ∩ Set.Iio u = Set.Ioo (0 : ℝ) u from
        Set.ext fun y ↦ ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans_le hu.2.le⟩, h.2⟩⟩,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hu.1, smul_eq_mul, mul_one]
  have hI2 : ∫ y in Set.Ioo (0 : ℝ) 1,
      (f u + Set.indicator (Set.Ioi u) (fun _ ↦ (1 : ℝ)) y) = f u + (1 - u) := by
    rw [integral_add hconst (h1c.indicator measurableSet_Ioi), setIntegral_const,
      Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num), sub_zero, one_smul,
      setIntegral_indicator measurableSet_Ioi, setIntegral_const, Measure.real_def,
      show Set.Ioo (0 : ℝ) 1 ∩ Set.Ioi u = Set.Ioo u 1 from
        Set.ext fun y ↦ ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hu.1.trans_lt h.1, h.2⟩, h.1⟩⟩,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hu.2.le), smul_eq_mul, mul_one]
  rw [setIntegral_circularQuantile_Ioo_eq_circularMean ν] at hle1 hle2
  rw [hI1] at hle1; rw [hI2] at hle2
  have hrem : t - circularQuantile ν (t - (circularMean ν - 1 / 2)) =
      (u - f u) + (circularMean ν - 1 / 2) := by dsimp [f, z] at hz_eq; linarith
  rw [hrem, abs_le]; constructor <;> linarith

/-- Exact equality `COT_2(Unif(𝕊¹), ν) = LCOT_2(Unif(𝕊¹), ν)` for `μ₀ = Unif(𝕊¹)`. -/
theorem cotDist_two_uniformSphereMeasure_eq_lcot2
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν] :
    cotDist 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ν =
      lcot2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ν := by
  have heq : (fun t : ℝ ↦ |t| ^ (2 : ℕ)) = fun t : ℝ ↦ |t| ^ (2 : ℝ) :=
    funext fun t ↦ (Real.rpow_natCast _ 2).symm
  have h1 : cotDist 2 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ν =
      Real.sqrt (cotShiftCost (fun t ↦ |t| ^ 2)
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ν) := by
    rw [Real.sqrt_eq_rpow, heq]
    simpa [one_div] using cotDist_eq_cotShiftCost_rpow (p := (2 : ℝ)) (by norm_num)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) ν
  rw [h1, cotShiftCost_sq_uniformSphereMeasure ν, lcot2_def]
  congr 1; refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have hμ₀ : (lcotEmbedding
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) t : UnitAddCircle) =
      0 := by
    rw [lcotEmbedding_apply, circularMean_uniformSphereMeasure,
      circularQuantile_uniformSphereMeasure, show t - (1 / 2 : ℝ) + 1 / 2 - t = 0 by ring,
      QuotientAddGroup.mk_zero]
  dsimp only
  rw [hμ₀, dist_zero_left, lcotEmbedding_apply,
    show t - circularMean ν + 1 / 2 = t - (circularMean ν - 1 / 2) by ring]
  have hle : |circularQuantile ν (t - (circularMean ν - 1 / 2)) - t| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_sub_comm, abs_one]; exact abs_sub_circularQuantile_antipodal_le_half ν t
  rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr hle, sq_abs]; ring

end Papers.arxiv_2411_06055

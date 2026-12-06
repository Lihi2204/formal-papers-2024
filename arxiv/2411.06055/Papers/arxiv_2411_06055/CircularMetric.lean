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

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2411_06055.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.Monotone
import TauCeti.Probability.Distributions.Uniform.AddCircle

/-!
# Metric Properties of LCOT, Uniform Slice Pushforward, and Two-Dimensional Reduction

This module establishes the metric and geometric properties of Linear Circular Optimal Transport
(`lcot2`) and its slice-level connection to Linear Spherical Sliced Optimal Transport (`lssot2`)
from Sections 2.1, 2.2, 3.1, and Appendix D of Xinran Liu, Yikun Bai, Rocío Díaz Martín, Kaiwen
Shi, Ashkan Shahbazi, Bennett A. Landman, Catie Chang, and Soheil Kolouri, *"Linear Spherical
Sliced Optimal Transport: A Fast Metric for Comparing Spherical Data"* (`arXiv:2411.06055v1`),
proved under standard Lean axioms:

1. **Metric Properties of `lcot2`** (`Section 2.2`): Nonnegativity, reflexivity,
   symmetry, sharp `1 / 2` diameter bound, triangle inequality via Minkowski's inequality on
   `L²((0, 1))`, identity of indiscernibles for Borel probability measures on `𝕊¹` via periodic
   quantile pushforward, and the metric space carrier `CircularLCOTSpace`.
2. **Uniform Sphere Pushforward and Embedding Integral Identity** (`Definition 3.1`, eq. `(11)`):
   Pushforward identity showing `sliceCoordProj U` maps the uniform probability measure on
   `𝕊^{d-1}` (`2 ≤ d`) to the uniform probability measure on `𝕊¹`, together with the equivalence
   between slice `lcot2²` and the ambient spherical `L²(𝕊^{d-1})` integral of `lssotEmbedding`.
3. **Full `O(2)`-Invariance in Dimension `d = 2`** (`Remark 3.2`): Rotation and reflection
   invariance of `lcot2`, the exact reduction `lssot2 (le_refl 2) ν₁ ν₂ = lcot2 ν₁ ν₂`, and the
   identity `greatCircleProj1 U x = x.1` for `d = 2`.

## Formalization notes

In `Remark 3.2` (`arXiv:2411.06055v1`), the intermediate prose states that for `d = 2` the
coordinate slice projection is the identity and `lssotEmbedding ν x U = lssotEmbedding ν x V` for
all `U, V ∈ V₂(ℝ²)`. While `greatCircleProj1 U x = x.1` holds (`greatCircleProj1_dim_two`) and
the headline conclusion `lssot2 (le_refl 2) ν₁ ν₂ = lcot2 ν₁ ν₂` holds via full `O(2)`-invariance
(`lcot2_slicePushforward_dim_two`, `lssot2_dim_two_eq_lcot2`), the coordinate map `sliceCoordProj`
and `lssotEmbedding` depend nontrivially on `U ∈ V₂(ℝ²)`
(`sliceCoordProj_and_lssotEmbedding_stiefelTwoNegId_ne`).
-/

public section

namespace Papers.arxiv_2411_06055

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace ENNReal Pointwise

private theorem restrict_Ioc_zero_one_eq_Ioo :
    Measure.restrict (volume : Measure ℝ) (Set.Ioc 0 1) =
      Measure.restrict volume (Set.Ioo 0 1) := by
  refine Measure.restrict_congr_set <| ae_iff.mpr <|
    measure_mono_null (t := {(1 : ℝ)}) (fun x hx ↦ ?_) Real.volume_singleton
  have hx' : ¬ (x ∈ Set.Ioc (0 : ℝ) 1 ↔ x ∈ Set.Ioo (0 : ℝ) 1) := hx
  rw [Set.mem_Ioc, Set.mem_Ioo] at hx'
  exact Set.mem_singleton_iff.mpr <| by_contra fun hne ↦
    hx' ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, lt_of_le_of_ne h1 hne⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, h1.le⟩⟩

private theorem restrict_Ico_zero_one_eq_Ioo :
    Measure.restrict (volume : Measure ℝ) (Set.Ico 0 1) =
      Measure.restrict volume (Set.Ioo 0 1) := by
  refine Measure.restrict_congr_set <| ae_iff.mpr <|
    measure_mono_null (t := {(0 : ℝ)}) (fun x hx ↦ ?_) Real.volume_singleton
  have hx' : ¬ (x ∈ Set.Ico (0 : ℝ) 1 ↔ x ∈ Set.Ioo (0 : ℝ) 1) := hx
  rw [Set.mem_Ico, Set.mem_Ioo] at hx'
  exact Set.mem_singleton_iff.mpr <| by_contra fun hne ↦
    hx' ⟨fun ⟨h0, h1⟩ ↦ ⟨lt_of_le_of_ne h0 (Ne.symm hne), h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h0.le, h1⟩⟩

private theorem measurable_intFract : Measurable (Int.fract : ℝ → ℝ) := by
  change Measurable fun x : ℝ ↦ x - (⌊x⌋ : ℝ)
  exact measurable_id.sub (measurable_from_top.comp (Int.floor_mono (R := ℝ)).measurable)

private theorem nonempty_lt_circularCdf
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) (u : ℝ) :
    {x : ℝ | u < circularCdf ν x}.Nonempty := by
  refine ⟨(⌊u⌋ : ℝ) + 1, ?_⟩
  change u < circularCdf ν ((⌊u⌋ : ℝ) + 1)
  have hval : circularCdf ν ((⌊u⌋ : ℝ) + 1) = (⌊u⌋ : ℝ) + 1 := by
    simpa using circularCdf_add_int ν 0 (⌊u⌋ + 1)
  rw [hval]; exact Int.lt_floor_add_one u

private theorem floor_le_of_lt_circularCdf
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν]
    {u x : ℝ} (hx : u < circularCdf ν x) : (⌊u⌋ : ℝ) ≤ x := by
  by_contra hlt; push Not at hlt
  have hle : circularCdf ν x ≤ (⌊u⌋ : ℝ) :=
    (monotone_circularCdf ν hlt.le).trans_eq (by simpa using circularCdf_add_int ν 0 ⌊u⌋)
  linarith [Int.floor_le u]

private theorem bddBelow_lt_circularCdf
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν]
    (u : ℝ) : BddBelow {x : ℝ | u < circularCdf ν x} :=
  ⟨(⌊u⌋ : ℝ), fun _ hx ↦ floor_le_of_lt_circularCdf ν hx⟩

/-! ## 1. Metric Properties of `lcot2` on Circular Probability Measures -/

/-- Borel measurability of `lcotEmbedding ν` for a circular probability measure `ν`. -/
@[fun_prop]
theorem measurable_lcotEmbedding
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν] :
    Measurable (lcotEmbedding ν) := by
  rw [lcotEmbedding_def]
  exact ((measurable_circularQuantile ν).comp
    ((measurable_id.sub measurable_const).add measurable_const)).sub measurable_id

/-- Strict `1`-periodicity `lcotEmbedding ν (t + 1) = lcotEmbedding ν t` on `ℝ`. -/
theorem periodic_lcotEmbedding
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν] :
    Function.Periodic (lcotEmbedding ν) 1 := fun t ↦ by
  rw [lcotEmbedding_apply, lcotEmbedding_apply]
  have harg : t + 1 - circularMean ν + 1 / 2 =
      (t - circularMean ν + 1 / 2) + ((1 : ℤ) : ℝ) := by push_cast; ring
  rw [harg, circularQuantile_add_int]; push_cast; ring

private theorem dist_unitAddCircle_le_half (x y : UnitAddCircle) : dist x y ≤ 1 / 2 := by
  rw [dist_eq_norm]
  simpa using AddCircle.norm_le_half_period (1 : ℝ) (x := x - y) one_ne_zero

/-- Nonnegativity `0 ≤ lcot2 ν₁ ν₂`. -/
theorem lcot2_nonneg (ν₁ ν₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    0 ≤ lcot2 ν₁ ν₂ := by
  rw [lcot2_def]; exact Real.sqrt_nonneg _

/-- Reflexivity `lcot2 ν ν = 0`. -/
@[simp, grind =]
theorem lcot2_self (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    lcot2 ν ν = 0 := by
  rw [lcot2_def]; simp

/-- Symmetry `lcot2 ν₁ ν₂ = lcot2 ν₂ ν₁`. -/
theorem lcot2_comm (ν₁ ν₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    lcot2 ν₁ ν₂ = lcot2 ν₂ ν₁ := by
  rw [lcot2_def, lcot2_def]; simp_rw [dist_comm]

private theorem measurable_dist_lcotEmbedding
    (ν₁ ν₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    Measurable fun t : ℝ ↦
      dist (lcotEmbedding ν₁ t : UnitAddCircle) (lcotEmbedding ν₂ t : UnitAddCircle) := by
  have hmk : Measurable ((↑) : ℝ → UnitAddCircle) :=
    (AddCircle.continuous_mk' (1 : ℝ)).measurable
  exact (hmk.comp (measurable_lcotEmbedding ν₁)).dist
    (hmk.comp (measurable_lcotEmbedding ν₂))

private theorem memLp_dist_lcotEmbedding
    (ν₁ ν₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    MemLp (fun t : ℝ ↦
        dist (lcotEmbedding ν₁ t : UnitAddCircle) (lcotEmbedding ν₂ t : UnitAddCircle))
      2 (Measure.restrict volume (Set.Ioo (0 : ℝ) 1)) := by
  have hfin : IsFiniteMeasure (Measure.restrict volume (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  refine MemLp.of_bound (measurable_dist_lcotEmbedding ν₁ ν₂).aestronglyMeasurable (1 / 2)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
  exact dist_unitAddCircle_le_half _ _

/-- Diameter bound `lcot2 ν₁ ν₂ ≤ 1 / 2` for circular probability measures. -/
theorem lcot2_le_half (ν₁ ν₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    lcot2 ν₁ ν₂ ≤ 1 / 2 := by
  rw [lcot2_def]
  let f : ℝ → ℝ := fun t ↦
    dist (lcotEmbedding ν₁ t : UnitAddCircle) (lcotEmbedding ν₂ t : UnitAddCircle) ^ 2
  have hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume := by
    simpa [IntegrableOn, f, Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using
      (memLp_dist_lcotEmbedding ν₁ ν₂).integrable_sq
  have hle : ∀ t : ℝ, f t ≤ 1 / 4 := fun t ↦ by
    dsimp [f]
    have hd := dist_unitAddCircle_le_half (lcotEmbedding ν₁ t : UnitAddCircle)
      (lcotEmbedding ν₂ t : UnitAddCircle)
    nlinarith [dist_nonneg (x := (lcotEmbedding ν₁ t : UnitAddCircle))
      (y := (lcotEmbedding ν₂ t : UnitAddCircle))]
  have hc : IntegrableOn (fun _ : ℝ ↦ (1 / 4 : ℝ)) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hint_le : (∫ t in Set.Ioo (0 : ℝ) 1, f t) ≤ 1 / 4 := by
    calc (∫ t in Set.Ioo (0 : ℝ) 1, f t)
      _ ≤ ∫ _ in Set.Ioo (0 : ℝ) 1, (1 / 4 : ℝ) := integral_mono hf hc hle
      _ = 1 / 4 := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by norm_num), sub_zero, one_smul]
  calc Real.sqrt (∫ t in Set.Ioo (0 : ℝ) 1, f t)
    _ ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hint_le
    _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by ring, Real.sqrt_sq (by norm_num)]

private theorem eLpNorm_dist_lcotEmbedding_eq_ofReal
    (ν₁ ν₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    eLpNorm (fun t : ℝ ↦
        dist (lcotEmbedding ν₁ t : UnitAddCircle) (lcotEmbedding ν₂ t : UnitAddCircle))
      2 (Measure.restrict volume (Set.Ioo (0 : ℝ) 1)) =
      ENNReal.ofReal (lcot2 ν₁ ν₂) := by
  rw [(memLp_dist_lcotEmbedding ν₁ ν₂).eLpNorm_eq_integral_rpow_norm
    two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  rw [ENNReal.toReal_ofNat, lcot2_def, Real.sqrt_eq_rpow, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, Real.rpow_two]

/-- Triangle inequality `lcot2 ν₁ ν₃ ≤ lcot2 ν₁ ν₂ + lcot2 ν₂ ν₃` for circular probability
measures. -/
theorem lcot2_triangle
    (ν₁ ν₂ ν₃ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] [IsProbabilityMeasure ν₃] :
    lcot2 ν₁ ν₃ ≤ lcot2 ν₁ ν₂ + lcot2 ν₂ ν₃ := by
  let μI : Measure ℝ := Measure.restrict volume (Set.Ioo (0 : ℝ) 1)
  let d₁₂ : ℝ → ℝ := fun t ↦
    dist (lcotEmbedding ν₁ t : UnitAddCircle) (lcotEmbedding ν₂ t : UnitAddCircle)
  let d₂₃ : ℝ → ℝ := fun t ↦
    dist (lcotEmbedding ν₂ t : UnitAddCircle) (lcotEmbedding ν₃ t : UnitAddCircle)
  let d₁₃ : ℝ → ℝ := fun t ↦
    dist (lcotEmbedding ν₁ t : UnitAddCircle) (lcotEmbedding ν₃ t : UnitAddCircle)
  have hmono : eLpNorm d₁₃ 2 μI ≤ eLpNorm (d₁₂ + d₂₃) 2 μI :=
    eLpNorm_mono_real (measurable_dist_lcotEmbedding ν₁ ν₃).aestronglyMeasurable fun t ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, Pi.add_apply]
      exact dist_triangle _ _ _
  have hle := hmono.trans (eLpNorm_add_le (by norm_num))
  rw [eLpNorm_dist_lcotEmbedding_eq_ofReal ν₁ ν₃, eLpNorm_dist_lcotEmbedding_eq_ofReal ν₁ ν₂,
    eLpNorm_dist_lcotEmbedding_eq_ofReal ν₂ ν₃,
    ← ENNReal.ofReal_add (lcot2_nonneg ν₁ ν₂) (lcot2_nonneg ν₂ ν₃),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (lcot2_nonneg ν₁ ν₂) (lcot2_nonneg ν₂ ν₃))] at hle
  exact hle

private theorem map_coe_unitAddCircle_restrict_Ioo :
    (Measure.restrict volume (Set.Ioo (0 : ℝ) 1)).map ((↑) : ℝ → UnitAddCircle) =
      (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  have hunif : TauCeti.Probability.uniformMeasure (0 : ℝ) (0 + 1) =
      Measure.restrict volume (Set.Ioo (0 : ℝ) 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul, zero_add,
      show (ENNReal.ofReal ((1 : ℝ) - 0))⁻¹ = 1 by simp, one_smul, restrict_Ioc_zero_one_eq_Ioo]
  rw [← hunif]
  exact TauCeti.Probability.map_coe_uniformMeasure (T := (1 : ℝ)) 0

private theorem map_unitCircleHomeomorph_circularQuantile_shift
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν]
    (α : ℝ) :
    (Measure.restrict volume (Set.Ioo (0 : ℝ) 1)).map
        (fun t : ℝ ↦ unitCircleHomeomorph (circularQuantile ν (t - α) : UnitAddCircle)) =
      ν := by
  let μI : Measure ℝ := Measure.restrict volume (Set.Ioo (0 : ℝ) 1)
  let hmk : Measurable ((↑) : ℝ → UnitAddCircle) :=
    (AddCircle.continuous_mk' (1 : ℝ)).measurable
  let F : UnitAddCircle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun θ ↦ unitCircleHomeomorph
      (circularQuantile ν (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) : UnitAddCircle)
  have hF_meas : Measurable F :=
    unitCircleHomeomorph.measurable.comp <| hmk.comp <|
      (measurable_circularQuantile ν).comp <|
        measurable_subtype_coe.comp (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).measurable
  have hF_coe : ∀ u : ℝ,
      F (u : UnitAddCircle) = unitCircleHomeomorph (circularQuantile ν u : UnitAddCircle) := by
    intro u; dsimp [F]; congr 1
    have hcoe : ((Int.fract u : ℝ) : UnitAddCircle) = (u : UnitAddCircle) := by
      rw [Int.fract, QuotientAddGroup.mk_sub]; simp
    have heq : (AddCircle.equivIco (1 : ℝ) 0 (u : UnitAddCircle) : ℝ) = Int.fract u := by
      rw [← hcoe]
      exact AddCircle.equivIco_coe_of_mem
        ⟨Int.fract_nonneg u, by linarith [Int.fract_lt_one u]⟩
    rw [heq]
    conv_rhs => rw [← Int.fract_add_floor u, circularQuantile_add_int]
    rw [QuotientAddGroup.mk_add, show (((⌊u⌋ : ℤ) : ℝ) : UnitAddCircle) = 0 by simp, add_zero]
  have hshift : ∀ β : ℝ,
      μI.map (fun t : ℝ ↦ unitCircleHomeomorph (circularQuantile ν (t - β) : UnitAddCircle)) =
        (AddCircle.haarAddCircle : Measure UnitAddCircle).map F := fun β ↦ by
    have hcomp : (fun t : ℝ ↦
        unitCircleHomeomorph (circularQuantile ν (t - β) : UnitAddCircle)) =
        (F ∘ fun θ : UnitAddCircle ↦ θ - (β : UnitAddCircle)) ∘
          ((↑) : ℝ → UnitAddCircle) := funext fun t ↦ by
      simp only [Function.comp_apply, ← QuotientAddGroup.mk_sub, hF_coe]
    have hsub_meas : Measurable (fun θ : UnitAddCircle ↦ θ - (β : UnitAddCircle)) :=
      measurable_id.sub measurable_const
    rw [hcomp, ← Measure.map_map (hF_meas.comp hsub_meas) hmk,
      map_coe_unitAddCircle_restrict_Ioo, ← Measure.map_map hF_meas hsub_meas,
      map_sub_right_eq_self]
  rw [hshift α, ← hshift 0]; simp only [sub_zero]
  have hae : (fun t : ℝ ↦ unitCircleHomeomorph (circularQuantile ν t : UnitAddCircle)) =ᵐ[μI]
      (fun t : ℝ ↦ unitCircleHomeomorph ((angleMeasure ν).quantile t : UnitAddCircle)) := by
    filter_upwards [circularQuantile_ae_eq_quantile_Ioo ν] with t ht; rw [ht]
  rw [Measure.map_congr hae]
  let gCircle : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun x ↦ unitCircleHomeomorph (x : UnitAddCircle)
  have hg_meas : Measurable gCircle := unitCircleHomeomorph.measurable.comp hmk
  have hcomp0 : (fun t : ℝ ↦
      unitCircleHomeomorph ((angleMeasure ν).quantile t : UnitAddCircle)) =
      gCircle ∘ (angleMeasure ν).quantile := rfl
  rw [hcomp0, ← Measure.map_map hg_meas (Measure.measurable_quantile _),
    Measure.map_quantile_volume_Ioo, angleMeasure_def,
    Measure.map_map hg_meas measurable_angleParam,
    show gCircle ∘ angleParam = id from funext fun z ↦ unitCircleHomeomorph_coe_angleParam z,
    Measure.map_id]

/-- Identity of indiscernibles `lcot2 ν₁ ν₂ = 0 ↔ ν₁ = ν₂` for Borel probability measures on `𝕊¹`.
-/
theorem lcot2_eq_zero_iff
    (ν₁ ν₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    lcot2 ν₁ ν₂ = 0 ↔ ν₁ = ν₂ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact lcot2_self ν₁⟩
  let μI : Measure ℝ := Measure.restrict volume (Set.Ioo (0 : ℝ) 1)
  let g : ℝ → ℝ := fun t ↦
    dist (lcotEmbedding ν₁ t : UnitAddCircle) (lcotEmbedding ν₂ t : UnitAddCircle) ^ 2
  have hg_int : Integrable g μI := (memLp_dist_lcotEmbedding ν₁ ν₂).integrable_sq
  have hg_nn : 0 ≤ᵐ[μI] g := Filter.Eventually.of_forall fun _ ↦ sq_nonneg _
  rw [lcot2_def] at h0
  have hint0 : ∫ t, g t ∂μI = 0 :=
    (Real.sqrt_eq_zero (integral_nonneg fun _ ↦ sq_nonneg _)).mp h0
  have hae0 : g =ᵐ[μI] 0 := (integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp hint0
  let α₁ : ℝ := circularMean ν₁ - 1 / 2
  let α₂ : ℝ := circularMean ν₂ - 1 / 2
  have hae_eq : (fun t : ℝ ↦
        unitCircleHomeomorph (circularQuantile ν₁ (t - α₁) : UnitAddCircle)) =ᵐ[μI]
      (fun t : ℝ ↦
        unitCircleHomeomorph (circularQuantile ν₂ (t - α₂) : UnitAddCircle)) := by
    filter_upwards [hae0] with t ht
    have hemb : (lcotEmbedding ν₁ t : UnitAddCircle) = (lcotEmbedding ν₂ t : UnitAddCircle) :=
      dist_eq_zero.mp (sq_eq_zero_iff.mp ht)
    have hq : (circularQuantile ν₁ (t - α₁) : UnitAddCircle) =
        (circularQuantile ν₂ (t - α₂) : UnitAddCircle) := by
      have h1 : (circularQuantile ν₁ (t - α₁) : UnitAddCircle) =
          (lcotEmbedding ν₁ t : UnitAddCircle) + (t : UnitAddCircle) := by
        rw [lcotEmbedding_apply, ← QuotientAddGroup.mk_add]; congr 1; dsimp [α₁]; ring
      have h2 : (circularQuantile ν₂ (t - α₂) : UnitAddCircle) =
          (lcotEmbedding ν₂ t : UnitAddCircle) + (t : UnitAddCircle) := by
        rw [lcotEmbedding_apply, ← QuotientAddGroup.mk_add]; congr 1; dsimp [α₂]; ring
      rw [h1, h2, hemb]
    exact congrArg unitCircleHomeomorph hq
  calc ν₁
    _ = μI.map (fun t : ℝ ↦
          unitCircleHomeomorph (circularQuantile ν₁ (t - α₁) : UnitAddCircle)) :=
      (map_unitCircleHomeomorph_circularQuantile_shift ν₁ α₁).symm
    _ = μI.map (fun t : ℝ ↦
          unitCircleHomeomorph (circularQuantile ν₂ (t - α₂) : UnitAddCircle)) :=
      Measure.map_congr hae_eq
    _ = ν₂ := map_unitCircleHomeomorph_circularQuantile_shift ν₂ α₂

/-- Space of Borel probability measures on `𝕊¹` equipped with the `lcot2` metric. -/
@[ext]
structure CircularLCOTSpace where
  /-- Underlying Borel probability measure on the unit circle `𝕊¹`. -/
  toProbabilityMeasure : ProbabilityMeasure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)

/-- Inhabited instance on `CircularLCOTSpace` witnessed by the uniform sphere probability measure.
-/
noncomputable instance instInhabitedCircularLCOTSpace : Inhabited CircularLCOTSpace :=
  ⟨⟨⟨TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)), inferInstance⟩⟩⟩

/-- Genuine `MetricSpace` structure on `CircularLCOTSpace` induced by `lcot2`. -/
noncomputable instance instMetricSpaceCircularLCOTSpace : MetricSpace CircularLCOTSpace where
  dist μ ν := lcot2 (μ.toProbabilityMeasure : Measure _) (ν.toProbabilityMeasure : Measure _)
  dist_self μ := lcot2_self _
  dist_comm μ ν := lcot2_comm _ _
  dist_triangle μ ν η := lcot2_triangle _ _ _
  eq_of_dist_eq_zero {μ ν} h := by
    ext1
    exact ProbabilityMeasure.toMeasure_injective
      ((lcot2_eq_zero_iff
        (μ.toProbabilityMeasure : Measure _) (ν.toProbabilityMeasure : Measure _)).mp h)

/-- Definitional formula for the metric on `CircularLCOTSpace`. -/
@[simp, grind =]
theorem dist_circularLCOTSpace_apply (μ ν : CircularLCOTSpace) :
    dist μ ν =
      lcot2 (μ.toProbabilityMeasure : Measure _) (ν.toProbabilityMeasure : Measure _) := by rfl

/-! ## 2. Uniform Sphere Pushforward and `L²` Embedding Representation -/

private theorem sliceTransposeApply_add {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
    (x y : EuclideanSpace ℝ (Fin d)) :
    sliceTransposeApply U (x + y) = sliceTransposeApply U x + sliceTransposeApply U y := by
  ext i; fin_cases i <;> simp [inner_add_right]

private theorem sliceTransposeApply_smul {d : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sliceTransposeApply U (c • x) = c • sliceTransposeApply U x := by
  ext i; fin_cases i <;> simp [real_inner_smul_right]

private theorem sliceTransposeApply_sub {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
    (x y : EuclideanSpace ℝ (Fin d)) :
    sliceTransposeApply U (x - y) = sliceTransposeApply U x - sliceTransposeApply U y := by
  ext i; fin_cases i <;> simp [inner_sub_right]

private theorem sliceApply_add {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
    (z w : EuclideanSpace ℝ (Fin 2)) :
    sliceApply U (z + w) = sliceApply U z + sliceApply U w := by
  simp [sliceApply_def, add_smul, add_add_add_comm]

/-- The orthogonal complement `slicePerp U` intersects `𝕊^{d-1}` in a surface-measure-zero set. -/
theorem toSphere_slicePerp_eq_zero {d : ℕ} (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          (x : EuclideanSpace ℝ (Fin d)) ∈ slicePerp U} = 0 := by
  let S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    {x | (x : EuclideanSpace ℝ (Fin d)) ∈ slicePerp U}
  have hclosed : IsClosed S :=
    (Submodule.isClosed_of_finiteDimensional (slicePerp U)).preimage continuous_subtype_val
  have hne_top : slicePerp U ≠ ⊤ := fun htop ↦ by
    have hmem : U.1 0 ∈ slicePerp U := htop ▸ Submodule.mem_top
    have h0 : sliceTransposeApply U (U.1 0) 0 = 0 := by rw [mem_slicePerp_iff.mp hmem]; simp
    obtain ⟨hn0, _, _⟩ := TauCeti.mem_stiefel_two_iff.mp U.2
    rw [sliceTransposeApply_apply_zero, real_inner_self_eq_norm_sq, hn0, one_pow] at h0
    exact one_ne_zero h0
  have hvol0 : (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (slicePerp U : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
    Measure.addHaar_submodule volume (slicePerp U) hne_top
  have hsub : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' S) ⊆
      (slicePerp U : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro _ ⟨r, _, _, ⟨x, hx, rfl⟩, rfl⟩; exact (slicePerp U).smul_mem r hx
  rw [Measure.toSphere_apply' volume hclosed.measurableSet,
    measure_mono_null hsub hvol0, mul_zero]

/-- The orthogonal complement `slicePerp U` intersects `𝕊^{d-1}` in a `uniformSphereMeasure`-null
set. -/
theorem uniformSphereMeasure_slicePerp_eq_zero {d : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          (x : EuclideanSpace ℝ (Fin d)) ∈ slicePerp U} = 0 := by
  rw [TauCeti.Probability.uniformSphereMeasure_def, smul_apply,
    toSphere_slicePerp_eq_zero U, smul_zero]

private noncomputable def liftSliceIsometry {d : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := sliceApply U (L (sliceTransposeApply U x)) +
    (x - sliceApply U (sliceTransposeApply U x))
  map_add' x y := by simp only [sliceTransposeApply_add, map_add, sliceApply_add]; abel
  map_smul' c x := by
    simp only [sliceTransposeApply_smul, map_smul, sliceApply_smul, RingHom.id_apply, smul_add,
      smul_sub]
  invFun x := sliceApply U (L.symm (sliceTransposeApply U x)) +
    (x - sliceApply U (sliceTransposeApply U x))
  left_inv x := by
    dsimp only
    rw [sliceTransposeApply_add, sliceTransposeApply_sliceApply, sliceTransposeApply_sub,
      sliceTransposeApply_sliceApply, sub_self, add_zero, L.symm_apply_apply]; abel
  right_inv x := by
    dsimp only
    rw [sliceTransposeApply_add, sliceTransposeApply_sliceApply, sliceTransposeApply_sub,
      sliceTransposeApply_sliceApply, sub_self, add_zero, L.apply_symm_apply]; abel
  norm_map' x := by
    let p := sliceApply U (sliceTransposeApply U x)
    let q := x - p
    have hqp : sliceTransposeApply U q = 0 := by
      dsimp [q, p]; rw [sliceTransposeApply_sub, sliceTransposeApply_sliceApply, sub_self]
    have horth : ∀ z, ⟪sliceApply U z, q⟫_ℝ = 0 := fun z ↦ by
      rw [inner_sliceApply_left, hqp, inner_zero_right]
    have hsq : ‖sliceApply U (L (sliceTransposeApply U x)) + q‖ ^ 2 = ‖x‖ ^ 2 := by
      have hx_eq : x = p + q := by dsimp [q]; abel
      have hpq : ⟪p, q⟫_ℝ = 0 := horth (sliceTransposeApply U x)
      calc ‖sliceApply U (L (sliceTransposeApply U x)) + q‖ ^ 2
        _ = ‖sliceApply U (L (sliceTransposeApply U x))‖ ^ 2 + ‖q‖ ^ 2 := by
          rw [norm_add_sq_real, horth, mul_zero, add_zero]
        _ = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by rw [norm_sliceApply_eq, L.norm_map, ← norm_sliceApply_eq U]
        _ = ‖x‖ ^ 2 := by rw [hx_eq, norm_add_sq_real, hpq, mul_zero, add_zero]
    change ‖sliceApply U (L (sliceTransposeApply U x)) + q‖ = ‖x‖
    nlinarith [norm_nonneg (sliceApply U (L (sliceTransposeApply U x)) + q), norm_nonneg x]

private theorem sliceCoordProj_liftSliceIsometry_of_notMem {d : ℕ}
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hx : (x : EuclideanSpace ℝ (Fin d)) ∉ slicePerp U) :
    sliceCoordProj U (Subtype.map (liftSliceIsometry U L) (fun y hy ↦ by simpa using hy) x) =
      Subtype.map L (fun z hz ↦ by simpa using hz) (sliceCoordProj U x) := by
  have hw_ne : sliceTransposeApply U (x : EuclideanSpace ℝ (Fin d)) ≠ 0 :=
    mt mem_slicePerp_iff.mpr hx
  have htr : sliceTransposeApply U (liftSliceIsometry U L (x : EuclideanSpace ℝ (Fin d))) =
      L (sliceTransposeApply U (x : EuclideanSpace ℝ (Fin d))) := by
    change sliceTransposeApply U (sliceApply U (L (sliceTransposeApply U x)) +
      ((x : EuclideanSpace ℝ (Fin d)) - sliceApply U (sliceTransposeApply U x))) = _
    rw [sliceTransposeApply_add, sliceTransposeApply_sliceApply, sliceTransposeApply_sub,
      sliceTransposeApply_sliceApply, sub_self, add_zero]
  have hLw_ne : sliceTransposeApply U
      (liftSliceIsometry U L (x : EuclideanSpace ℝ (Fin d))) ≠ 0 := by
    rw [htr]; exact fun h0 ↦ hw_ne (L.injective (h0.trans L.map_zero.symm))
  ext i
  change (sliceCoordProj U (Subtype.map (liftSliceIsometry U L) _ x) :
    EuclideanSpace ℝ (Fin 2)) i = (L (sliceCoordProj U x : EuclideanSpace ℝ (Fin 2))) i
  rw [coe_sliceCoordProj_of_ne_zero hLw_ne, coe_sliceCoordProj_of_ne_zero hw_ne]
  change (‖sliceTransposeApply U (liftSliceIsometry U L x)‖⁻¹ •
      sliceTransposeApply U (liftSliceIsometry U L x)) i =
    (L (‖sliceTransposeApply U x‖⁻¹ • sliceTransposeApply U x)) i
  rw [htr, L.norm_map, map_smul]

private noncomputable def planeRotIsometry (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2
    ![Real.cos (2 * π * θ) * z 0 - Real.sin (2 * π * θ) * z 1,
      Real.sin (2 * π * θ) * z 0 + Real.cos (2 * π * θ) * z 1]
  map_add' z w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c z := by ext i; fin_cases i <;> simp <;> ring
  invFun z := WithLp.toLp 2
    ![Real.cos (2 * π * θ) * z 0 + Real.sin (2 * π * θ) * z 1,
      -Real.sin (2 * π * θ) * z 0 + Real.cos (2 * π * θ) * z 1]
  left_inv z := by
    dsimp only; have hcs := Real.cos_sq_add_sin_sq (2 * π * θ)
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    · linear_combination z 0 * hcs
    · linear_combination z 1 * hcs
  right_inv z := by
    dsimp only; have hcs := Real.cos_sq_add_sin_sq (2 * π * θ)
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    · linear_combination z 0 * hcs
    · linear_combination z 1 * hcs
  norm_map' z := by
    have hcs := Real.cos_sq_add_sin_sq (2 * π * θ)
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2
      ![Real.cos (2 * π * θ) * z 0 - Real.sin (2 * π * θ) * z 1,
        Real.sin (2 * π * θ) * z 0 + Real.cos (2 * π * θ) * z 1]
    have hsq : ‖v‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [v, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (z 0 ^ 2 + z 1 ^ 2) * hcs
    change ‖v‖ = ‖z‖; nlinarith [norm_nonneg v, norm_nonneg z]

private theorem unitCircleHomeomorph_symm_planeRotIsometry (θ : ℝ)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    unitCircleHomeomorph.symm
        (Subtype.map (planeRotIsometry θ) (fun y hy ↦ by simpa using hy) z) =
      (θ : UnitAddCircle) + unitCircleHomeomorph.symm z := by
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (unitCircleHomeomorph.symm z)
  have hz : z = unitCircleHomeomorph (t : UnitAddCircle) := by
    rw [ht]; exact (unitCircleHomeomorph.apply_symm_apply z).symm
  rw [hz, Homeomorph.symm_apply_apply]
  apply unitCircleHomeomorph.injective
  rw [Homeomorph.apply_symm_apply, ← QuotientAddGroup.mk_add]
  ext i
  change (planeRotIsometry θ (unitCircleHomeomorph (t : UnitAddCircle) :
      EuclideanSpace ℝ (Fin 2))) i =
    (unitCircleHomeomorph (((θ + t : ℝ) : UnitAddCircle)) : EuclideanSpace ℝ (Fin 2)) i
  rw [unitCircleHomeomorph_coe_apply, unitCircleHomeomorph_coe_apply,
    show 2 * π * (θ + t) = 2 * π * θ + 2 * π * t by ring]
  fin_cases i
  · exact (Real.cos_add _ _).symm
  · exact (Real.sin_add _ _).symm

/-- Pushing the uniform probability measure on `𝕊^{d-1}` (`2 ≤ d`) forward along
`sliceCoordProj U` yields the uniform probability measure on `𝕊¹`. -/
theorem map_sliceCoordProj_uniformSphereMeasure {d : ℕ} (hd : 2 ≤ d)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        (sliceCoordProj U) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
  let μd := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  have hne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have hprob_μd : IsProbabilityMeasure μd := inferInstance
  let ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    μd.map (sliceCoordProj U)
  have hprob_ν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sliceCoordProj U).aemeasurable).mpr
      inferInstance
  have hinv_L : ∀ L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      ν.map (Subtype.map L fun z hz ↦ by simpa using hz) = ν := fun L ↦ by
    let gL : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      Subtype.map L fun z hz ↦ by simpa using hz
    let gQ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      Subtype.map (liftSliceIsometry U L) fun x hx ↦ by simpa using hx
    have hgL_meas : Measurable gL :=
      (Continuous.subtype_mk (L.continuous.comp continuous_subtype_val)
        fun z ↦ by simp).measurable
    have hgQ_meas : Measurable gQ :=
      (Continuous.subtype_mk ((liftSliceIsometry U L).continuous.comp continuous_subtype_val)
        fun x ↦ by simp).measurable
    have hae : gL ∘ sliceCoordProj U =ᵐ[μd] sliceCoordProj U ∘ gQ := by
      filter_upwards [compl_mem_ae_iff.mpr (uniformSphereMeasure_slicePerp_eq_zero U)]
        with x hx
      exact (sliceCoordProj_liftSliceIsometry_of_notMem U L hx).symm
    dsimp [ν]
    rw [Measure.map_map hgL_meas (measurable_sliceCoordProj U), Measure.map_congr hae,
      ← Measure.map_map (measurable_sliceCoordProj U) hgQ_meas,
      (liftSliceIsometry U L).map_uniformSphereMeasure]
  let η : Measure UnitAddCircle := ν.map unitCircleHomeomorph.symm
  have hprob_η : IsProbabilityMeasure η :=
    (Measure.isProbabilityMeasure_map_iff unitCircleHomeomorph.symm.measurable.aemeasurable).mpr
      inferInstance
  have hinv_η : Measure.IsAddLeftInvariant η := ⟨fun a ↦
    Quotient.inductionOn a fun θ ↦ by
      let gθ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        Subtype.map (planeRotIsometry θ) fun z hz ↦ by simpa using hz
      have hgθ_meas : Measurable gθ :=
        (Continuous.subtype_mk ((planeRotIsometry θ).continuous.comp continuous_subtype_val)
          fun z ↦ by simp).measurable
      have hcomp : ((θ : UnitAddCircle) + ·) ∘ unitCircleHomeomorph.symm =
          unitCircleHomeomorph.symm ∘ gθ :=
        funext fun z ↦ (unitCircleHomeomorph_symm_planeRotIsometry θ z).symm
      dsimp [η]
      rw [Measure.map_map (measurable_const_add (θ : UnitAddCircle))
        unitCircleHomeomorph.symm.measurable, hcomp,
        ← Measure.map_map unitCircleHomeomorph.symm.measurable hgθ_meas,
        hinv_L (planeRotIsometry θ)]⟩
  have hhaar_η : Measure.IsAddHaarMeasure η :=
    Measure.isAddHaarMeasure_of_isCompact_nonempty_interior _ Set.univ isCompact_univ
      (by simp) (by simp) (by simp)
  have hη : η = AddCircle.haarAddCircle := Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _
  calc ν
    _ = η.map unitCircleHomeomorph := by
      dsimp [η]
      rw [Measure.map_map unitCircleHomeomorph.measurable unitCircleHomeomorph.symm.measurable,
        show (unitCircleHomeomorph : UnitAddCircle → _) ∘ unitCircleHomeomorph.symm = id from
          funext fun z ↦ unitCircleHomeomorph.apply_symm_apply z, Measure.map_id]
    _ = (AddCircle.haarAddCircle : Measure UnitAddCircle).map unitCircleHomeomorph := by rw [hη]
    _ = TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) :=
      map_unitCircleHomeomorph_haarAddCircle

/-- `slicePushforward U` preserves the uniform sphere probability measure (`2 ≤ d`). -/
@[simp, grind =]
theorem slicePushforward_uniformSphereMeasure {d : ℕ} (hd : 2 ≤ d)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2) :
    slicePushforward U (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
  rw [slicePushforward_def]; exact map_sliceCoordProj_uniformSphereMeasure hd U

/-- Equivalence between `lcot2 (slicePushforward U ν₁) (slicePushforward U ν₂) ^ 2` and the
ambient spherical `L²(𝕊^{d-1})` integral of `lssotEmbedding`. -/
theorem lcot2_sq_slicePushforward_eq_integral_lssotEmbedding {d : ℕ} (hd : 2 ≤ d)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin d)) 2)
    (ν₁ ν₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    lcot2 (slicePushforward U ν₁) (slicePushforward U ν₂) ^ 2 =
      ∫ x, dist (lssotEmbedding ν₁ x U : UnitAddCircle)
        (lssotEmbedding ν₂ x U : UnitAddCircle) ^ 2
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  let g : ℝ → ℝ := fun t ↦
    dist (circularQuantile (slicePushforward U ν₁)
        (t - circularMean (slicePushforward U ν₁) + 1 / 2) : UnitAddCircle)
      (circularQuantile (slicePushforward U ν₂)
        (t - circularMean (slicePushforward U ν₂) + 1 / 2) : UnitAddCircle) ^ 2
  have hmk : Measurable ((↑) : ℝ → UnitAddCircle) :=
    (AddCircle.continuous_mk' (1 : ℝ)).measurable
  have hg_meas : Measurable g :=
    ((hmk.comp <| (measurable_circularQuantile _).comp <|
      (measurable_id.sub measurable_const).add measurable_const).dist
      (hmk.comp <| (measurable_circularQuantile _).comp <|
        (measurable_id.sub measurable_const).add measurable_const)).pow_const 2
  have hg_eq : ∀ t : ℝ,
      dist (lcotEmbedding (slicePushforward U ν₁) t : UnitAddCircle)
        (lcotEmbedding (slicePushforward U ν₂) t : UnitAddCircle) ^ 2 = g t := fun t ↦ by
    dsimp [g]
    rw [lcotEmbedding_apply, lcotEmbedding_apply, QuotientAddGroup.mk_sub,
      QuotientAddGroup.mk_sub, dist_sub_right]
  have hmap : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
      (angleParam ∘ sliceCoordProj U) =
      Measure.restrict volume (Set.Ioo (0 : ℝ) 1) := by
    rw [← Measure.map_map measurable_angleParam (measurable_sliceCoordProj U),
      map_sliceCoordProj_uniformSphereMeasure hd U, map_angleParam_uniformSphereMeasure,
      restrict_Ico_zero_one_eq_Ioo]
  rw [lcot2_def, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  simp_rw [hg_eq]
  rw [← hmap, integral_map (measurable_angleParam.comp (measurable_sliceCoordProj U)).aemeasurable
    hg_meas.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [g, lssotEmbedding_apply])

/-- Representation of `lssot2 hd ν₁ ν₂ ^ 2` as a double integral over `V₂(ℝᵈ)` and `𝕊^{d-1}` of
squared circular distance between `lssotEmbedding` values. -/
theorem lssot2_sq_eq_integral_lssotEmbedding {d : ℕ} (hd : 2 ≤ d)
    (ν₁ ν₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    lssot2 hd ν₁ ν₂ ^ 2 =
      ∫ U, (∫ x, dist (lssotEmbedding ν₁ x U : UnitAddCircle)
          (lssotEmbedding ν₂ x U : UnitAddCircle) ^ 2
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
        ∂stiefelUniformMeasure d hd := by
  rw [lssot2_def, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  simp_rw [lcot2_sq_slicePushforward_eq_integral_lssotEmbedding hd _ ν₁ ν₂]

/-! ## 3. Full `O(2)`-Invariance of `lcot2` and Two-Dimensional Reduction -/

/-- Rotation of `𝕊¹` by an angle class `β ∈ UnitAddCircle`. -/
noncomputable def circleRot (β : UnitAddCircle)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  unitCircleHomeomorph (unitCircleHomeomorph.symm z + β)

/-- Definitional expansion of `circleRot`. -/
theorem circleRot_def (β : UnitAddCircle) :
    circleRot β = fun z ↦ unitCircleHomeomorph (unitCircleHomeomorph.symm z + β) := by rfl

/-- Pointwise evaluation of `circleRot`. -/
@[simp, grind =]
theorem circleRot_apply (β : UnitAddCircle)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleRot β z = unitCircleHomeomorph (unitCircleHomeomorph.symm z + β) := by rfl

/-- Borel measurability of `circleRot β`. -/
@[fun_prop]
theorem measurable_circleRot (β : UnitAddCircle) : Measurable (circleRot β) := by
  rw [circleRot_def]
  exact unitCircleHomeomorph.measurable.comp
    (unitCircleHomeomorph.symm.measurable.add measurable_const)

/-- Reflection (angle negation) on `𝕊¹` induced by `θ ↦ -θ` on `UnitAddCircle`. -/
noncomputable def circleNeg (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  unitCircleHomeomorph (-unitCircleHomeomorph.symm z)

/-- Definitional expansion of `circleNeg`. -/
theorem circleNeg_def :
    circleNeg = fun z ↦ unitCircleHomeomorph (-unitCircleHomeomorph.symm z) := by rfl

/-- Pointwise evaluation of `circleNeg`. -/
@[simp, grind =]
theorem circleNeg_apply (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleNeg z = unitCircleHomeomorph (-unitCircleHomeomorph.symm z) := by rfl

/-- Borel measurability of `circleNeg`. -/
@[fun_prop]
theorem measurable_circleNeg : Measurable circleNeg := by
  rw [circleNeg_def]
  exact unitCircleHomeomorph.measurable.comp unitCircleHomeomorph.symm.measurable.neg

private instance instIsProbMapCircleRot (β : UnitAddCircle)
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ν.map (circleRot β)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_circleRot β).aemeasurable).mpr inferInstance

private instance instIsProbMapCircleNeg
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ν.map circleNeg) :=
  (Measure.isProbabilityMeasure_map_iff measurable_circleNeg.aemeasurable).mpr inferInstance

private theorem angleMeasure_real_inter_Ico
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) (s : Set ℝ) :
    (angleMeasure ν).real s = (angleMeasure ν).real (s ∩ Set.Ico (0 : ℝ) 1) := by
  have hdiff : angleMeasure ν (s \ Set.Ico (0 : ℝ) 1) = 0 :=
    measure_mono_null (fun _ hx ↦ hx.2) (angleMeasure_compl_Ico ν)
  have heq : angleMeasure ν s = angleMeasure ν (s ∩ Set.Ico (0 : ℝ) 1) := by
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    calc angleMeasure ν s
      _ ≤ angleMeasure ν ((s ∩ Set.Ico (0 : ℝ) 1) ∪ (s \ Set.Ico (0 : ℝ) 1)) :=
        measure_mono fun x hx ↦
          if h : x ∈ Set.Ico (0 : ℝ) 1 then Or.inl ⟨hx, h⟩ else Or.inr ⟨hx, h⟩
      _ ≤ angleMeasure ν (s ∩ Set.Ico (0 : ℝ) 1) + angleMeasure ν (s \ Set.Ico (0 : ℝ) 1) :=
        measure_union_le _ _
      _ = angleMeasure ν (s ∩ Set.Ico (0 : ℝ) 1) := by rw [hdiff, add_zero]
  simp only [Measure.real_def, heq]

private theorem angleMeasure_real_Ico_zero_one
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν] :
    (angleMeasure ν).real (Set.Ico (0 : ℝ) 1) = 1 := by
  have hu := angleMeasure_real_inter_Ico ν Set.univ
  rw [Set.univ_inter, probReal_univ] at hu; exact hu.symm

private theorem fract_of_neg_one_le_lt_zero {x : ℝ} (h1 : -1 ≤ x) (h2 : x < 0) :
    ⌊x⌋ = -1 ∧ Int.fract x = 1 + x := by
  have hfl : ⌊x⌋ = -1 := by rw [Int.floor_eq_iff]; push_cast; exact ⟨h1, by linarith⟩
  exact ⟨hfl, by rw [Int.fract, hfl]; push_cast; ring⟩

private theorem setIntegral_one_sub_Ioo (f : ℝ → ℝ) :
    (∫ w in Set.Ioo (0 : ℝ) 1, f (1 - w)) = ∫ s in Set.Ioo (0 : ℝ) 1, f s := by
  rw [← restrict_Ioc_zero_one_eq_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left f 1, sub_self, sub_zero,
    intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_zero_one_eq_Ioo]

private theorem integrableOn_circularQuantile_add
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν]
    (c : ℝ) :
    IntegrableOn (fun u : ℝ ↦ circularQuantile ν (u + c)) (Set.Ioo (0 : ℝ) 1) volume := by
  refine IntegrableOn.of_bound measure_Ioo_lt_top
    ((measurable_circularQuantile ν).comp
      (measurable_id.add measurable_const)).aestronglyMeasurable (|c| + 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  obtain ⟨hlo, hhi⟩ := floor_le_circularQuantile_and_le_floor_add_one ν (u + c)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hu.1, hu.2, Int.floor_le (u + c), Int.lt_floor_add_one (u + c),
    le_abs_self c, neg_le_abs c]

private theorem setIntegral_circularQuantile_add_const
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν]
    (c : ℝ) :
    (∫ u in Set.Ioo (0 : ℝ) 1, circularQuantile ν (u + c)) = circularMean ν + c := by
  let g : ℝ → ℝ := fun t ↦ t - circularQuantile ν t
  have hg_per : Function.Periodic g 1 := fun t ↦ by
    dsimp [g]; have h1 := circularQuantile_add_int ν t 1; push_cast at h1; linarith
  have hint_u : IntegrableOn (fun u : ℝ ↦ u) (Set.Ioo (0 : ℝ) 1) volume := by
    refine IntegrableOn.of_bound measure_Ioo_lt_top measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_eq_abs, abs_of_pos hu.1]; exact hu.2.le
  have hint_uc : IntegrableOn (fun u : ℝ ↦ u + c) (Set.Ioo (0 : ℝ) 1) volume :=
    hint_u.add (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  have hint_q0 : IntegrableOn (circularQuantile ν) (Set.Ioo (0 : ℝ) 1) volume := by
    simpa using integrableOn_circularQuantile_add ν 0
  have hg_eq : (∫ u in Set.Ioo (0 : ℝ) 1, g (u + c)) = ∫ u in Set.Ioo (0 : ℝ) 1, g u := by
    rw [← restrict_Ioc_zero_one_eq_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_add_right g c, show (1 : ℝ) + c = (0 + c) + 1 by ring,
      hg_per.intervalIntegral_add_eq (0 + c) 0, zero_add,
      intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_zero_one_eq_Ioo]
  have hid_0 : (∫ u in Set.Ioo (0 : ℝ) 1, u) = 1 / 2 := by
    rw [← restrict_Ioc_zero_one_eq_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_id]; norm_num
  have hid_c : (∫ u in Set.Ioo (0 : ℝ) 1, (u + c)) = 1 / 2 + c := by
    rw [integral_add hint_u (integrableOn_const (hs := measure_Ioo_lt_top.ne)), hid_0,
      setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num), sub_zero, one_smul]
  have hsub_c : (∫ u in Set.Ioo (0 : ℝ) 1, g (u + c)) =
      (1 / 2 + c) - ∫ u in Set.Ioo (0 : ℝ) 1, circularQuantile ν (u + c) := by
    dsimp [g]; rw [integral_sub hint_uc (integrableOn_circularQuantile_add ν c), hid_c]
  have hsub_0 : (∫ u in Set.Ioo (0 : ℝ) 1, g u) = 1 / 2 - circularMean ν := by
    dsimp [g]
    rw [integral_sub hint_u hint_q0, hid_0, setIntegral_circularQuantile_Ioo_eq_circularMean ν]
  linarith [hg_eq, hsub_c, hsub_0]

private theorem angleParam_circleRot (β : UnitAddCircle)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    angleParam (circleRot β z) =
      Int.fract (angleParam z + (AddCircle.equivIco (1 : ℝ) 0 β : ℝ)) := by
  set b : ℝ := (AddCircle.equivIco (1 : ℝ) 0 β : ℝ)
  have hcoe : ((Int.fract (angleParam z + b) : ℝ) : UnitAddCircle) =
      unitCircleHomeomorph.symm z + β := by
    rw [Int.fract, QuotientAddGroup.mk_sub,
      show (((⌊angleParam z + b⌋ : ℤ) : ℝ) : UnitAddCircle) = 0 by simp,
      sub_zero, QuotientAddGroup.mk_add, coe_angleParam]
    congr 1; exact AddCircle.coe_equivIco
  rw [show circleRot β z =
      unitCircleHomeomorph ((Int.fract (angleParam z + b) : ℝ) : UnitAddCircle) by
    rw [circleRot_apply, hcoe],
    angleParam_unitCircleHomeomorph_coe ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩]

private theorem circularCdf_map_circleRot
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν]
    (β : UnitAddCircle) (x : ℝ) :
    let b : ℝ := (AddCircle.equivIco (1 : ℝ) 0 β : ℝ)
    circularCdf (ν.map (circleRot β)) x = circularCdf ν (x - b) - circularCdf ν (-b) := by
  intro b
  have hb_mem : b ∈ Set.Ico (0 : ℝ) 1 := by
    have h := (AddCircle.equivIco (1 : ℝ) 0 β).2; exact ⟨h.1, by linarith [h.2]⟩
  suffices hIco : ∀ y ∈ Set.Ico (0 : ℝ) 1,
      circularCdf (ν.map (circleRot β)) y = circularCdf ν (y - b) - circularCdf ν (-b) by
    conv_lhs => rw [← Int.fract_add_floor x, circularCdf_add_int]
    rw [hIco (Int.fract x) ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩,
      show x - b = (Int.fract x - b) + (⌊x⌋ : ℝ) by linarith [Int.fract_add_floor x],
      circularCdf_add_int]; ring
  intro y hy
  rcases hb_mem.1.eq_or_lt with hb0 | hb_pos
  · have hβ0 : β = 0 := by
      have hc : (b : UnitAddCircle) = β := AddCircle.coe_equivIco
      rw [← hb0] at hc; simpa using hc.symm
    rw [show circleRot β = id from funext fun z ↦ by simp [hβ0], Measure.map_id, ← hb0,
      sub_zero, neg_zero, circularCdf_zero, sub_zero]
  · have hb_lt : b < 1 := hb_mem.2
    have hmeas_fb : Measurable (fun t : ℝ ↦ Int.fract (t + b)) :=
      measurable_intFract.comp (measurable_id.add measurable_const)
    have hmap_am : angleMeasure (ν.map (circleRot β)) =
        (angleMeasure ν).map (fun t : ℝ ↦ Int.fract (t + b)) := by
      rw [angleMeasure_def, angleMeasure_def,
        Measure.map_map measurable_angleParam (measurable_circleRot β),
        Measure.map_map hmeas_fb measurable_angleParam]
      congr 1; ext z; exact angleParam_circleRot β z
    obtain ⟨hfl_neg, hfr_neg⟩ := fract_of_neg_one_le_lt_zero (x := -b) (by linarith) (by linarith)
    have hcdf_neg : circularCdf ν (-b) =
        (angleMeasure ν).real (Set.Ico (0 : ℝ) (1 - b)) - 1 := by
      rw [circularCdf_apply, hfr_neg, hfl_neg, show 1 + -b = 1 - b by ring]; push_cast; ring
    have hlhs : circularCdf (ν.map (circleRot β)) y =
        (angleMeasure ν).real
          (((fun t : ℝ ↦ Int.fract (t + b)) ⁻¹' Set.Ico (0 : ℝ) y) ∩ Set.Ico (0 : ℝ) 1) := by
      rw [circularCdf_of_mem_Ico _ hy, hmap_am, Measure.real_def,
        Measure.map_apply hmeas_fb measurableSet_Ico, ← Measure.real_def,
        angleMeasure_real_inter_Ico]
    have hfr_on : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        Int.fract (t + b) = if t < 1 - b then t + b else t + b - 1 := fun t ht ↦ by
      split_ifs with hlt
      · exact Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith⟩
      · have hfl1 : ⌊t + b⌋ = 1 := by
          rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [ht.2]
        rw [Int.fract, hfl1]; push_cast; ring
    rcases lt_or_ge y b with hyb | hyb
    · have hset : ((fun t : ℝ ↦ Int.fract (t + b)) ⁻¹' Set.Ico (0 : ℝ) y) ∩
          Set.Ico (0 : ℝ) 1 = Set.Ico (1 - b) (1 - b + y) := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
        refine ⟨fun ⟨h1, ht⟩ ↦ ?_, fun ht ↦ ?_⟩
        · rw [hfr_on t ht] at h1; split_ifs at h1 with hlt
          · exfalso; linarith
          · exact ⟨by linarith, by linarith⟩
        · have ht_mem : t ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          refine ⟨?_, ht_mem⟩
          rw [hfr_on t ht_mem, ite_eq_right_iff.mpr fun h ↦ absurd ht.1 (not_le_of_gt h)]
          exact ⟨by linarith, by linarith⟩
      obtain ⟨hfl_yb, hfr_yb⟩ :=
        fract_of_neg_one_le_lt_zero (x := y - b) (by linarith [hy.1]) (by linarith)
      have hdisj : Disjoint (Set.Ico (0 : ℝ) (1 - b)) (Set.Ico (1 - b) (1 - b + y)) :=
        Set.disjoint_iff.mpr fun t ⟨h1, h2⟩ ↦ not_lt_of_ge h2.1 h1.2
      have hadd := measureReal_union (μ := angleMeasure ν) hdisj measurableSet_Ico
      rw [Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith [hy.1])] at hadd
      rw [hlhs, hset, circularCdf_apply, hfr_yb, hfl_yb, hcdf_neg,
        show 1 + (y - b) = 1 - b + y by ring]; push_cast; linarith
    · have hset : ((fun t : ℝ ↦ Int.fract (t + b)) ⁻¹' Set.Ico (0 : ℝ) y) ∩
          Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) (y - b) ∪ Set.Ico (1 - b) 1 := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_union, Set.mem_Ico]
        refine ⟨fun ⟨h1, ht⟩ ↦ ?_, fun ht ↦ ?_⟩
        · rw [hfr_on t ht] at h1; split_ifs at h1 with hlt
          · exact Or.inl ⟨ht.1, by linarith⟩
          · exact Or.inr ⟨by linarith, ht.2⟩
        · rcases ht with ht1 | ht2
          · have ht_mem : t ∈ Set.Ico (0 : ℝ) 1 := ⟨ht1.1, by linarith [hy.2]⟩
            refine ⟨?_, ht_mem⟩
            rw [hfr_on t ht_mem, ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hy.2]) h]
            exact ⟨by linarith, by linarith⟩
          · have ht_mem : t ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, ht2.2⟩
            refine ⟨?_, ht_mem⟩
            rw [hfr_on t ht_mem, ite_eq_right_iff.mpr fun h ↦ absurd ht2.1 (not_le_of_gt h)]
            exact ⟨by linarith, by linarith⟩
      have hdisj1 : Disjoint (Set.Ico (0 : ℝ) (y - b)) (Set.Ico (1 - b) 1) :=
        Set.disjoint_iff.mpr fun t ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1, hy.2]
      have hdisj01 : Disjoint (Set.Ico (0 : ℝ) (1 - b)) (Set.Ico (1 - b) 1) :=
        Set.disjoint_iff.mpr fun t ⟨h1, h2⟩ ↦ not_lt_of_ge h2.1 h1.2
      have htot : (angleMeasure ν).real (Set.Ico (0 : ℝ) (1 - b)) +
          (angleMeasure ν).real (Set.Ico (1 - b) 1) = 1 := by
        rw [← measureReal_union hdisj01 measurableSet_Ico,
          Set.Ico_union_Ico_eq_Ico (by linarith) (by linarith), angleMeasure_real_Ico_zero_one]
      rw [hlhs, hset, measureReal_union hdisj1 measurableSet_Ico,
        circularCdf_of_mem_Ico ν ⟨by linarith, by linarith [hy.2]⟩, hcdf_neg]
      linarith

private theorem circularQuantile_map_circleRot
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν]
    (β : UnitAddCircle) (u : ℝ) :
    let b : ℝ := (AddCircle.equivIco (1 : ℝ) 0 β : ℝ)
    circularQuantile (ν.map (circleRot β)) u =
      circularQuantile ν (u + circularCdf ν (-b)) + b := by
  intro b
  let w : ℝ := u + circularCdf ν (-b)
  have hset : {x : ℝ | u < circularCdf (ν.map (circleRot β)) x} =
      (fun y : ℝ ↦ y + b) '' {y : ℝ | w < circularCdf ν y} := by
    ext x; refine ⟨fun hx ↦ ?_, ?_⟩
    · change u < circularCdf (ν.map (circleRot β)) x at hx
      rw [circularCdf_map_circleRot ν β x] at hx
      exact ⟨x - b, show w < circularCdf ν (x - b) by dsimp [w]; linarith, by ring⟩
    · rintro ⟨y, hy, rfl⟩
      change w < circularCdf ν y at hy
      change u < circularCdf (ν.map (circleRot β)) (y + b)
      rw [circularCdf_map_circleRot ν β (y + b), add_sub_cancel_right]; dsimp [w] at hy; linarith
  have hbdd_img : BddBelow ((fun y : ℝ ↦ y + b) '' {y : ℝ | w < circularCdf ν y}) := by
    refine ⟨(⌊w⌋ : ℝ) + b, ?_⟩
    rintro _ ⟨y, hy, rfl⟩; dsimp only; linarith [floor_le_of_lt_circularCdf ν hy]
  rw [circularQuantile_apply, circularQuantile_apply, hset]
  refine le_antisymm ?_ ?_
  · have hle : sInf ((fun y : ℝ ↦ y + b) '' {y : ℝ | w < circularCdf ν y}) - b ≤
        sInf {y : ℝ | w < circularCdf ν y} :=
      le_csInf (nonempty_lt_circularCdf ν w) fun y hy ↦ by
        linarith [csInf_le hbdd_img ⟨y, hy, rfl⟩]
    linarith
  · refine le_csInf ((nonempty_lt_circularCdf ν w).image _) ?_
    rintro _ ⟨y, hy, rfl⟩; dsimp only; linarith [csInf_le (bddBelow_lt_circularCdf ν w) hy]

private theorem lcotEmbedding_map_circleRot
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν]
    (β : UnitAddCircle) (t : ℝ) :
    lcotEmbedding (ν.map (circleRot β)) t =
      lcotEmbedding ν (t - (AddCircle.equivIco (1 : ℝ) 0 β : ℝ)) := by
  let b : ℝ := (AddCircle.equivIco (1 : ℝ) 0 β : ℝ)
  have hmean : circularMean (ν.map (circleRot β)) =
      circularMean ν + b + circularCdf ν (-b) := by
    rw [← setIntegral_circularQuantile_Ioo_eq_circularMean (ν.map (circleRot β))]
    simp_rw [circularQuantile_map_circleRot ν β]
    rw [integral_add (integrableOn_circularQuantile_add ν _)
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
      setIntegral_circularQuantile_add_const, setIntegral_const, Measure.real_def,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num), sub_zero, one_smul]; ring
  rw [lcotEmbedding_apply, circularQuantile_map_circleRot ν β, hmean, lcotEmbedding_apply]
  change circularQuantile ν
      (t - (circularMean ν + b + circularCdf ν (-b)) + 1 / 2 + circularCdf ν (-b)) + b - t =
    circularQuantile ν (t - b - circularMean ν + 1 / 2) - (t - b)
  rw [show t - (circularMean ν + b + circularCdf ν (-b)) + 1 / 2 + circularCdf ν (-b) =
      t - b - circularMean ν + 1 / 2 by ring]; ring

/-- Rotation invariance of `lcot2` on `𝕊¹`. -/
theorem lcot2_map_rot (β : UnitAddCircle)
    (ν₁ ν₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    lcot2 (ν₁.map (circleRot β)) (ν₂.map (circleRot β)) = lcot2 ν₁ ν₂ := by
  let b : ℝ := (AddCircle.equivIco (1 : ℝ) 0 β : ℝ)
  let g : ℝ → ℝ := fun t ↦
    dist (lcotEmbedding ν₁ t : UnitAddCircle) (lcotEmbedding ν₂ t : UnitAddCircle) ^ 2
  have hg_per : Function.Periodic g 1 := fun t ↦ by
    dsimp [g]; rw [periodic_lcotEmbedding ν₁ t, periodic_lcotEmbedding ν₂ t]
  rw [lcot2_def, lcot2_def]; congr 1
  simp_rw [lcotEmbedding_map_circleRot _ β]
  change (∫ t in Set.Ioo (0 : ℝ) 1, g (t - b)) = ∫ t in Set.Ioo (0 : ℝ) 1, g t
  rw [← restrict_Ioc_zero_one_eq_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_right g b, show (1 : ℝ) - b = (0 - b) + 1 by ring,
    hg_per.intervalIntegral_add_eq (0 - b) 0, zero_add,
    intervalIntegral.integral_of_le zero_le_one, restrict_Ioc_zero_one_eq_Ioo]

private theorem angleParam_circleNeg
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    angleParam (circleNeg z) = Int.fract (-angleParam z) := by
  have hcoe : ((Int.fract (-angleParam z) : ℝ) : UnitAddCircle) =
      -unitCircleHomeomorph.symm z := by
    rw [Int.fract, QuotientAddGroup.mk_sub,
      show (((⌊-angleParam z⌋ : ℤ) : ℝ) : UnitAddCircle) = 0 by simp,
      sub_zero, QuotientAddGroup.mk_neg, coe_angleParam]
  rw [show circleNeg z =
      unitCircleHomeomorph ((Int.fract (-angleParam z) : ℝ) : UnitAddCircle) by
    rw [circleNeg_apply, hcoe],
    angleParam_unitCircleHomeomorph_coe ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩]

private theorem circularCdf_map_circleNeg_bounds
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν]
    (x : ℝ) :
    let p₀ : ℝ := (angleMeasure ν).real {0}
    circularCdf (ν.map circleNeg) x ≤ 1 + p₀ - circularCdf ν (1 - x) ∧
      ∀ ε : ℝ, 0 < ε →
        1 + p₀ - circularCdf ν (1 - (x - ε)) ≤ circularCdf (ν.map circleNeg) x := by
  intro p₀
  let G : ℝ → ℝ := fun y ↦ 1 + p₀ - circularCdf ν (1 - y)
  have hG_mono : Monotone G := fun y₁ y₂ hy ↦ by
    dsimp [G]; linarith [monotone_circularCdf ν (show 1 - y₂ ≤ 1 - y₁ by linarith)]
  have hG_add_int : ∀ (y : ℝ) (n : ℤ), G (y + n) = G y + n := fun y n ↦ by
    dsimp [G]; rw [show 1 - (y + (n : ℝ)) = (1 - y) - (n : ℝ) by ring, circularCdf_sub_int]; ring
  have hmeas_fn : Measurable (fun t : ℝ ↦ Int.fract (-t)) :=
    measurable_intFract.comp measurable_neg
  have hmap_am : angleMeasure (ν.map circleNeg) =
      (angleMeasure ν).map (fun t : ℝ ↦ Int.fract (-t)) := by
    rw [angleMeasure_def, angleMeasure_def,
      Measure.map_map measurable_angleParam measurable_circleNeg,
      Measure.map_map hmeas_fn measurable_angleParam]
    congr 1; ext z; exact angleParam_circleNeg z
  have hpre_Ioo : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      circularCdf (ν.map circleNeg) y =
        (angleMeasure ν).real ({(0 : ℝ)} ∪ Set.Ioo (1 - y) 1) := fun y hy ↦ by
    rw [circularCdf_of_mem_Ico _ ⟨hy.1.le, hy.2⟩, hmap_am, Measure.real_def,
      Measure.map_apply hmeas_fn measurableSet_Ico, ← Measure.real_def,
      angleMeasure_real_inter_Ico]
    congr 1; ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_Ioo]
    refine ⟨fun ⟨h1, ht⟩ ↦ ?_, fun ht ↦ ?_⟩
    · rcases ht.1.eq_or_lt with rfl | ht_pos
      · exact Or.inl rfl
      · obtain ⟨_, hfr⟩ :=
          fract_of_neg_one_le_lt_zero (x := -t) (by linarith [ht.2]) (by linarith)
        rw [hfr] at h1; exact Or.inr ⟨by linarith [h1.2], ht.2⟩
    · rcases ht with rfl | ht_ioo
      · simp [hy.1]
      · have ht_pos : 0 < t := by linarith [ht_ioo.1, hy.2]
        obtain ⟨_, hfr⟩ :=
          fract_of_neg_one_le_lt_zero (x := -t) (by linarith [ht_ioo.2]) (by linarith)
        rw [hfr]; exact ⟨⟨by linarith [ht_ioo.2], by linarith [ht_ioo.1]⟩, ⟨ht_pos.le, ht_ioo.2⟩⟩
  have htot_Ico := angleMeasure_real_Ico_zero_one ν
  have hupper_Ico : ∀ y ∈ Set.Ico (0 : ℝ) 1, circularCdf (ν.map circleNeg) y ≤ G y := by
    intro y hy
    rcases hy.1.eq_or_lt with rfl | hy_pos
    · rw [circularCdf_zero]; dsimp [G]
      rw [sub_zero, circularCdf_one]; dsimp [p₀]
      linarith [measureReal_nonneg (μ := angleMeasure ν) (s := {(0 : ℝ)})]
    · rw [hpre_Ioo y ⟨hy_pos, hy.2⟩]; dsimp [G]
      rw [circularCdf_of_mem_Ico ν ⟨by linarith [hy.2], by linarith⟩]
      let A : Set ℝ := {(0 : ℝ)} ∪ Set.Ioo (1 - y) 1
      let B : Set ℝ := Set.Ico (0 : ℝ) (1 - y)
      have hinter : A ∩ B = {(0 : ℝ)} := by
        ext t; simp only [A, B, Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff,
          Set.mem_Ioo, Set.mem_Ico]
        refine ⟨fun ⟨ha, hb⟩ ↦ ?_, fun ht ↦ ?_⟩
        · rcases ha with rfl | hioo; · rfl
          · exfalso; linarith [hioo.1, hb.2]
        · subst ht; exact ⟨Or.inl rfl, ⟨le_rfl, by linarith [hy.2]⟩⟩
      have hunion_sub : A ∪ B ⊆ Set.Ico (0 : ℝ) 1 := by
        intro t ht; rcases ht with (rfl | hioo) | hb
        · exact ⟨le_rfl, zero_lt_one⟩
        · exact ⟨by linarith [hioo.1, hy.2], hioo.2⟩
        · exact ⟨hb.1, by linarith [hb.2, hy_pos]⟩
      have hu_le := (measureReal_mono (μ := angleMeasure ν) hunion_sub).trans_eq htot_Ico
      have hsum := measureReal_union_add_inter (μ := angleMeasure ν) (s := A)
        (t := B) measurableSet_Ico
      rw [hinter] at hsum
      change (angleMeasure ν).real A ≤ 1 + p₀ - (angleMeasure ν).real B; dsimp [p₀]; linarith
  have hlower_Ioo : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∀ δ : ℝ, 0 < δ → δ < y →
      G (y - δ) ≤ circularCdf (ν.map circleNeg) y := by
    intro y hy δ hδ hδy
    rw [hpre_Ioo y hy]; dsimp [G]
    rw [circularCdf_of_mem_Ico ν ⟨by linarith [hy.2], by linarith⟩]
    let A : Set ℝ := {(0 : ℝ)} ∪ Set.Ioo (1 - y) 1
    let B' : Set ℝ := Set.Ico (0 : ℝ) (1 - (y - δ))
    have hunion : A ∪ B' = Set.Ico (0 : ℝ) 1 := by
      ext t; simp only [A, B', Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioo, Set.mem_Ico]
      refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
      · rcases ht with (rfl | hioo) | hb
        · exact ⟨le_rfl, zero_lt_one⟩
        · exact ⟨by linarith [hioo.1, hy.2], hioo.2⟩
        · exact ⟨hb.1, by linarith [hb.2, hδy]⟩
      · rcases lt_or_ge t (1 - (y - δ)) with hlt | hge
        · exact Or.inr ⟨ht.1, hlt⟩
        · exact Or.inl (Or.inr ⟨by linarith, ht.2⟩)
    have hp0_le : p₀ ≤ (angleMeasure ν).real (A ∩ B') := measureReal_mono fun t ht ↦ by
      rw [Set.mem_singleton_iff] at ht; subst ht; exact ⟨Or.inl rfl, ⟨le_rfl, by linarith [hy.2]⟩⟩
    have hsum := measureReal_union_add_inter (μ := angleMeasure ν) (s := A)
      (t := B') measurableSet_Ico
    rw [hunion, htot_Ico] at hsum
    change 1 + p₀ - (angleMeasure ν).real B' ≤ (angleMeasure ν).real A; linarith
  refine ⟨?_, fun ε hε ↦ ?_⟩
  · conv_lhs => rw [← Int.fract_add_floor x, circularCdf_add_int]
    conv_rhs => rw [show 1 - x = 1 - (Int.fract x + (⌊x⌋ : ℝ)) by rw [Int.fract_add_floor]]
    have h := hupper_Ico (Int.fract x) ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
    have hg := hG_add_int (Int.fract x) ⌊x⌋
    dsimp [G] at h hg ⊢; linarith
  · let y : ℝ := Int.fract x
    have hy : y ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
    suffices h_y : G (y - ε) ≤ circularCdf (ν.map circleNeg) y by
      have hg := hG_add_int (y - ε) ⌊x⌋
      rw [show x = y + (⌊x⌋ : ℝ) from (Int.fract_add_floor x).symm, circularCdf_add_int]
      rw [show y - ε + (⌊x⌋ : ℝ) = y + (⌊x⌋ : ℝ) - ε by ring] at hg
      dsimp [G] at h_y hg ⊢; linarith
    rcases hy.1.eq_or_lt with hy0 | hy_pos
    · rw [← hy0, circularCdf_zero, zero_sub]
      let δ : ℝ := min ε (1 / 2)
      have hδ_pos : 0 < δ := lt_min hε (by norm_num)
      have hle2 : G (-δ) ≤ 0 := by
        dsimp [G]
        rw [show 1 - -δ = δ + ((1 : ℤ) : ℝ) by push_cast; ring, circularCdf_add_int,
          circularCdf_of_mem_Ico ν ⟨hδ_pos.le, (min_le_right ε (1 / 2)).trans_lt (by norm_num)⟩]
        have hp0 : p₀ ≤ (angleMeasure ν).real (Set.Ico 0 δ) := measureReal_mono fun t ht ↦ by
          rw [Set.mem_singleton_iff] at ht; subst ht; exact ⟨le_rfl, hδ_pos⟩
        push_cast; linarith
      exact (hG_mono (by linarith [min_le_left ε (1 / 2)])).trans hle2
    · exact (hG_mono (by linarith [min_le_left ε (y / 2)])).trans
        (hlower_Ioo y ⟨hy_pos, hy.2⟩ (min ε (y / 2)) (lt_min hε (half_pos hy_pos))
          ((min_le_right ε (y / 2)).trans_lt (half_lt_self hy_pos)))

private theorem circularQuantile_map_circleNeg_of_continuousAt
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν]
    {u : ℝ} (hcont : ContinuousAt (circularQuantile ν) u) :
    circularQuantile (ν.map circleNeg) (1 + (angleMeasure ν).real {0} - u) =
      1 - circularQuantile ν u := by
  let p₀ : ℝ := (angleMeasure ν).real {0}
  let v : ℝ := 1 + p₀ - u
  let q : ℝ := circularQuantile ν u
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (η / 2) (half_pos hη)
    have hdist : |circularQuantile ν (u - δ / 2) - q| < η / 2 := by
      simpa [Real.dist_eq, q] using hδ (show dist (u - δ / 2) u < δ by
        rw [Real.dist_eq, show u - δ / 2 - u = -(δ / 2) by ring, abs_neg,
          abs_of_pos (half_pos hδ_pos)]
        exact half_lt_self hδ_pos)
    have hcdf_le : circularCdf ν (q - η / 2) ≤ u - δ / 2 := by
      by_contra hgt; push Not at hgt
      have hle_inf : circularQuantile ν (u - δ / 2) ≤ q - η / 2 := by
        rw [circularQuantile_apply]
        exact csInf_le (bddBelow_lt_circularCdf ν (u - δ / 2)) hgt
      linarith [(abs_lt.mp hdist).1]
    have hlow := (circularCdf_map_circleNeg_bounds ν (1 - q + η)).2 (η / 2) (half_pos hη)
    rw [show 1 - (1 - q + η - η / 2) = q - η / 2 by ring] at hlow
    conv_lhs => rw [circularQuantile_apply]
    refine csInf_le (bddBelow_lt_circularCdf (ν.map circleNeg) v) ?_
    change v < circularCdf (ν.map circleNeg) (1 - q + η); dsimp [v, p₀] at *; linarith
  · conv_rhs => rw [circularQuantile_apply]
    refine le_csInf (nonempty_lt_circularCdf (ν.map circleNeg) v) fun x hx ↦ ?_
    change v < circularCdf (ν.map circleNeg) x at hx
    have hcdf_lt : circularCdf ν (1 - x) < u := by
      dsimp [v, p₀] at *; linarith [(circularCdf_map_circleNeg_bounds ν x).1]
    have h1x_le : 1 - x ≤ q := by
      by_contra hgt; push Not at hgt
      rw [show q = sInf {z : ℝ | u < circularCdf ν z} from circularQuantile_apply ν u] at hgt
      obtain ⟨z, hz_mem, hz_lt⟩ := exists_lt_of_csInf_lt (nonempty_lt_circularCdf ν u) hgt
      change u < circularCdf ν z at hz_mem; linarith [monotone_circularCdf ν hz_lt.le]
    linarith

private theorem lcotEmbedding_map_circleNeg_ae
    (ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) [IsProbabilityMeasure ν] :
    (fun t : ℝ ↦ lcotEmbedding (ν.map circleNeg) (1 - t)) =ᵐ[volume]
      fun t : ℝ ↦ -lcotEmbedding ν t := by
  let p₀ : ℝ := (angleMeasure ν).real {0}
  let D : Set ℝ := {u : ℝ | ¬ ContinuousAt (circularQuantile ν) u}
  have hD_cnt : D.Countable := (monotone_circularQuantile ν).countable_not_continuousAt
  have hmean : circularMean (ν.map circleNeg) = 1 - circularMean ν - p₀ := by
    let D' : Set ℝ := (fun w : ℝ ↦ 1 + p₀ - w) ⁻¹' D
    have hD'_cnt : D'.Countable :=
      hD_cnt.preimage (fun _ _ h ↦ by linarith : Function.Injective fun w : ℝ ↦ 1 + p₀ - w)
    have hD'_null : Measure.restrict volume (Set.Ioo (0 : ℝ) 1) D' = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le (Set.Ioo (0 : ℝ) 1) D').trans_eq
        (hD'_cnt.measure_zero volume))
    let g : ℝ → ℝ := fun u ↦ 1 - circularQuantile ν (u + p₀)
    have hae_w : circularQuantile (ν.map circleNeg)
        =ᵐ[Measure.restrict volume (Set.Ioo (0 : ℝ) 1)] fun w : ℝ ↦ g (1 - w) := by
      filter_upwards [compl_mem_ae_iff.mpr hD'_null] with w hw
      dsimp [g]
      rw [show 1 - w + p₀ = 1 + p₀ - w by ring]
      simpa [p₀, show 1 + p₀ - (1 + p₀ - w) = w by ring] using
        circularQuantile_map_circleNeg_of_continuousAt ν (by_contra fun h ↦ hw h)
    rw [← setIntegral_circularQuantile_Ioo_eq_circularMean (ν.map circleNeg),
      integral_congr_ae hae_w, setIntegral_one_sub_Ioo g]
    dsimp [g]
    rw [integral_sub (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        (integrableOn_circularQuantile_add ν p₀),
      setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num), sub_zero, one_smul,
      setIntegral_circularQuantile_add_const]; ring
  let Dt : Set ℝ := (fun t : ℝ ↦ t - circularMean ν + 1 / 2) ⁻¹' D
  have hDt_cnt : Dt.Countable :=
    hD_cnt.preimage
      (fun _ _ h ↦ by linarith : Function.Injective fun t : ℝ ↦ t - circularMean ν + 1 / 2)
  filter_upwards [compl_mem_ae_iff.mpr (hDt_cnt.measure_zero volume)] with t ht
  rw [lcotEmbedding_apply, hmean, lcotEmbedding_apply,
    show 1 - t - (1 - circularMean ν - p₀) + 1 / 2 =
      1 + p₀ - (t - circularMean ν + 1 / 2) by ring,
    circularQuantile_map_circleNeg_of_continuousAt ν (by_contra fun h ↦ ht h)]; ring

/-- Reflection invariance of `lcot2` on `𝕊¹`. -/
theorem lcot2_map_neg
    (ν₁ ν₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    lcot2 (ν₁.map circleNeg) (ν₂.map circleNeg) = lcot2 ν₁ ν₂ := by
  let fStar : ℝ → ℝ := fun s ↦
    dist (lcotEmbedding (ν₁.map circleNeg) s : UnitAddCircle)
      (lcotEmbedding (ν₂.map circleNeg) s : UnitAddCircle) ^ 2
  have hae : (fun t : ℝ ↦ fStar (1 - t)) =ᵐ[Measure.restrict volume (Set.Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ dist (lcotEmbedding ν₁ t : UnitAddCircle)
        (lcotEmbedding ν₂ t : UnitAddCircle) ^ 2 := by
    filter_upwards [ae_restrict_of_ae (lcotEmbedding_map_circleNeg_ae ν₁),
      ae_restrict_of_ae (lcotEmbedding_map_circleNeg_ae ν₂)] with t ht₁ ht₂
    dsimp [fStar]; rw [ht₁, ht₂, QuotientAddGroup.mk_neg, QuotientAddGroup.mk_neg, dist_neg_neg]
  rw [lcot2_def, lcot2_def]; congr 1
  exact (setIntegral_one_sub_Ioo fStar).symm.trans (integral_congr_ae hae)

/-- In dimension `d = 2`, every Stiefel two-frame spans all of `ℝ²`. -/
theorem slicePlane_dim_two_eq_top
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 2)) 2) :
    slicePlane U = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [slicePlane_def, finrank_span_eq_card (TauCeti.mem_stiefel_iff.mp U.2).linearIndependent,
    finrank_euclideanSpace_fin, Fintype.card_fin]

/-- In dimension `d = 2`, the ambient great-circle projection `greatCircleProj1 U` is the identity
`x ↦ x.1` for every `U ∈ V₂(ℝ²)`. -/
theorem greatCircleProj1_dim_two
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 2)) 2)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    greatCircleProj1 U x = x.1 := by
  have hmem : (x : EuclideanSpace ℝ (Fin 2)) ∈ slicePlane U := by
    rw [slicePlane_dim_two_eq_top]; trivial
  have heq := eq_sliceApply_sliceTransposeApply_of_mem_slicePlane hmem
  have hnorm : ‖sliceTransposeApply U (x : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [← norm_sliceApply_sliceTransposeApply, heq, norm_eq_of_mem_sphere]
  rw [greatCircleProj1_def, heq, hnorm, inv_one, one_smul]

private theorem sliceCoordProj_dim_two_eq_rot_or_rot_neg
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 2)) 2) :
    (∃ β : UnitAddCircle, sliceCoordProj U = circleRot β) ∨
      ∃ β : UnitAddCircle, sliceCoordProj U = circleRot β ∘ circleNeg := by
  obtain ⟨hn0, hn1, h01⟩ := TauCeti.mem_stiefel_two_iff.mp U.2
  let q0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨U.1 0, by simp [hn0]⟩
  obtain ⟨α, hα⟩ := QuotientAddGroup.mk_surjective (unitCircleHomeomorph.symm q0)
  have hq0_eq :
      U.1 0 = (unitCircleHomeomorph (α : UnitAddCircle) : EuclideanSpace ℝ (Fin 2)) := by
    have h := congrArg (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (z : EuclideanSpace ℝ (Fin 2))) (unitCircleHomeomorph.apply_symm_apply q0)
    rw [hα]; exact h.symm
  set c : ℝ := Real.cos (2 * π * α); set s : ℝ := Real.sin (2 * π * α)
  have hu0_0 : U.1 0 0 = c := by rw [hq0_eq, unitCircleHomeomorph_coe_apply]; rfl
  have hu0_1 : U.1 0 1 = s := by rw [hq0_eq, unitCircleHomeomorph_coe_apply]; rfl
  set u : ℝ := U.1 1 0; set v : ℝ := U.1 1 1
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * π * α)
  have huv : u ^ 2 + v ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hn1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow] at h
    simpa [u, v, Real.norm_eq_abs, sq_abs] using h
  have horth : c * u + s * v = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h01
    simpa [hu0_0, hu0_1, u, v, mul_comm] using h01
  have hdet_sq : (s * u - c * v) ^ 2 = 1 :=
    (show (s * u - c * v) ^ 2 = (c ^ 2 + s ^ 2) * (u ^ 2 + v ^ 2) - (c * u + s * v) ^ 2 by
      ring).trans (by rw [hcs, huv, horth]; ring)
  have hproj_coe : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (sliceCoordProj U z : EuclideanSpace ℝ (Fin 2)) =
        sliceTransposeApply U (z : EuclideanSpace ℝ (Fin 2)) := fun z ↦ by
    have hmem : (z : EuclideanSpace ℝ (Fin 2)) ∈ slicePlane U := by
      rw [slicePlane_dim_two_eq_top]; trivial
    have heq := eq_sliceApply_sliceTransposeApply_of_mem_slicePlane hmem
    have hnorm : ‖sliceTransposeApply U (z : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [← norm_sliceApply_sliceTransposeApply, heq, norm_eq_of_mem_sphere]
    rw [coe_sliceCoordProj_of_ne_zero (fun h0 ↦ zero_ne_one (by rwa [h0, norm_zero] at hnorm)),
      hnorm, inv_one, one_smul]
  rcases sq_eq_one_iff.mp hdet_sq with hdet | hdet
  · right
    have hu_eq : u = s := by linear_combination c * horth + s * hdet - u * hcs
    have hv_eq : v = -c := by linear_combination s * horth - c * hdet - v * hcs
    refine ⟨(α : UnitAddCircle), funext fun z ↦ ?_⟩
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (unitCircleHomeomorph.symm z)
    have hz : z = unitCircleHomeomorph (t : UnitAddCircle) := by
      rw [ht]; exact (unitCircleHomeomorph.apply_symm_apply z).symm
    ext i; rw [hproj_coe z, hz]
    simp only [Function.comp_apply, circleNeg_apply, circleRot_apply, Homeomorph.symm_apply_apply,
      ← QuotientAddGroup.mk_neg, ← QuotientAddGroup.mk_add, unitCircleHomeomorph_coe_apply]
    fin_cases i
    · simp only [Fin.zero_eta, sliceTransposeApply_apply_zero, Matrix.cons_val_zero,
        PiLp.inner_apply, Fin.sum_univ_two, hu0_0, hu0_1, c, s, Matrix.cons_val_one,
        RCLike.inner_apply, conj_trivial]
      rw [show 2 * π * (-t + α) = 2 * π * α - 2 * π * t by ring, Real.cos_sub]; ring
    · simp only [Fin.mk_one, sliceTransposeApply_apply_one, Matrix.cons_val_one,
        PiLp.inner_apply, Fin.sum_univ_two, u, v, hu_eq, hv_eq, c, s, Matrix.cons_val_zero,
        RCLike.inner_apply, conj_trivial]
      rw [show 2 * π * (-t + α) = 2 * π * α - 2 * π * t by ring, Real.sin_sub]; ring
  · left
    have hu_eq : u = -s := by linear_combination c * horth + s * hdet - u * hcs
    have hv_eq : v = c := by linear_combination s * horth - c * hdet - v * hcs
    refine ⟨((-α : ℝ) : UnitAddCircle), funext fun z ↦ ?_⟩
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (unitCircleHomeomorph.symm z)
    have hz : z = unitCircleHomeomorph (t : UnitAddCircle) := by
      rw [ht]; exact (unitCircleHomeomorph.apply_symm_apply z).symm
    ext i; rw [hproj_coe z, hz]
    simp only [circleRot_apply, Homeomorph.symm_apply_apply, ← QuotientAddGroup.mk_add,
      unitCircleHomeomorph_coe_apply]
    fin_cases i
    · simp only [Fin.zero_eta, sliceTransposeApply_apply_zero, Matrix.cons_val_zero,
        PiLp.inner_apply, Fin.sum_univ_two, hu0_0, hu0_1, c, s, Matrix.cons_val_one,
        RCLike.inner_apply, conj_trivial]
      rw [show 2 * π * (t + -α) = 2 * π * t - 2 * π * α by ring, Real.cos_sub]
    · simp only [Fin.mk_one, sliceTransposeApply_apply_one, Matrix.cons_val_one,
        PiLp.inner_apply, Fin.sum_univ_two, u, v, hu_eq, hv_eq, c, s, Matrix.cons_val_zero,
        RCLike.inner_apply, conj_trivial]
      rw [show 2 * π * (t + -α) = 2 * π * t - 2 * π * α by ring, Real.sin_sub]; ring

/-- Full `O(2)`-invariance of `lcot2`: for every Stiefel two-frame `U ∈ V₂(ℝ²)` and all circular
probability measures `ν₁, ν₂`, `lcot2` is preserved under `slicePushforward U`. -/
theorem lcot2_slicePushforward_dim_two
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin 2)) 2)
    (ν₁ ν₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    lcot2 (slicePushforward U ν₁) (slicePushforward U ν₂) = lcot2 ν₁ ν₂ := by
  rw [slicePushforward_def, slicePushforward_def]
  rcases sliceCoordProj_dim_two_eq_rot_or_rot_neg U with ⟨β, hrot⟩ | ⟨β, hrefl⟩
  · rw [hrot]; exact lcot2_map_rot β ν₁ ν₂
  · rw [hrefl, ← Measure.map_map (measurable_circleRot β) measurable_circleNeg,
      ← Measure.map_map (measurable_circleRot β) measurable_circleNeg,
      lcot2_map_rot β, lcot2_map_neg]

/-- In dimension `d = 2`, `lssot2` coincides identically with `lcot2` for all Borel probability
measures on `𝕊¹`. -/
theorem lssot2_dim_two_eq_lcot2
    (ν₁ ν₂ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    lssot2 (le_refl 2) ν₁ ν₂ = lcot2 ν₁ ν₂ := by
  rw [lssot2_def]
  simp_rw [lcot2_slicePushforward_dim_two _ ν₁ ν₂]
  rw [integral_const, probReal_univ, one_smul, Real.sqrt_sq (lcot2_nonneg ν₁ ν₂)]

/-- Standard identity Stiefel frame `I₂ ∈ V₂(ℝ²)`. -/
noncomputable def stiefelTwoId : TauCeti.stiefel (EuclideanSpace ℝ (Fin 2)) 2 :=
  ⟨fun j ↦ EuclideanSpace.single j 1, by
    rw [TauCeti.mem_stiefel_iff, orthonormal_iff_ite]; intro j k
    rw [EuclideanSpace.inner_single_right, EuclideanSpace.single, PiLp.ofLp_single,
      Pi.single_apply]; simp [eq_comm]⟩

/-- Definitional expansion of `stiefelTwoId`. -/
theorem stiefelTwoId_def :
    (stiefelTwoId : Fin 2 → EuclideanSpace ℝ (Fin 2)) =
      fun j ↦ EuclideanSpace.single j 1 := by rfl

/-- Column evaluation of `stiefelTwoId`. -/
@[simp, grind =]
theorem coe_stiefelTwoId_apply (j : Fin 2) :
    stiefelTwoId.1 j = EuclideanSpace.single j 1 := by rfl

/-- Negated Stiefel frame `-I₂ ∈ V₂(ℝ²)`. -/
noncomputable def stiefelTwoNegId : TauCeti.stiefel (EuclideanSpace ℝ (Fin 2)) 2 :=
  ⟨fun j ↦ -EuclideanSpace.single j 1, by
    rw [TauCeti.mem_stiefel_iff, orthonormal_iff_ite]; intro j k
    rw [inner_neg_left, inner_neg_right, neg_neg, EuclideanSpace.inner_single_right,
      EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]; simp [eq_comm]⟩

/-- Definitional expansion of `stiefelTwoNegId`. -/
theorem stiefelTwoNegId_def :
    (stiefelTwoNegId : Fin 2 → EuclideanSpace ℝ (Fin 2)) =
      fun j ↦ -EuclideanSpace.single j 1 := by rfl

/-- Column evaluation of `stiefelTwoNegId`. -/
@[simp, grind =]
theorem coe_stiefelTwoNegId_apply (j : Fin 2) :
    stiefelTwoNegId.1 j = -EuclideanSpace.single j 1 := by rfl

private theorem circularQuantile_dirac_half
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circularQuantile (Measure.dirac z) (1 / 2) = angleParam z := by
  rw [circularQuantile_eq_upperQuantile_of_mem_Ioo _ ⟨by norm_num, by norm_num⟩,
    angleMeasure_def, Measure.map_dirac' measurable_angleParam]
  set a : ℝ := angleParam z
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
    by_contra hlt; push Not at hlt
    have hle := (Measure.le_upperQuantile_iff (Measure.dirac a)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mp hlt.le
    rw [Measure.real_def, Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_mem (by simp [hε]), Pi.one_apply, ENNReal.toReal_one] at hle
    norm_num at hle) ?_
  rw [Measure.le_upperQuantile_iff (Measure.dirac a) (by norm_num) (by norm_num),
    Measure.real_def, Measure.dirac_apply' _ measurableSet_Iio,
    Set.indicator_of_notMem (by simp), ENNReal.toReal_zero]; norm_num

/-- Explicit two-dimensional Stiefel witness showing that `sliceCoordProj` and `lssotEmbedding`
depend nontrivially on `U ∈ V₂(ℝ²)`: for `U = -I₂` versus `V = I₂` and `ν = δ_{(1, 0)}`,
`sliceCoordProj (-I₂) (1, 0) ≠ (1, 0)` and `lssotEmbedding ν (1, 0) (-I₂)` differs from
`lssotEmbedding ν (1, 0) I₂` both in `ℝ` and in `UnitAddCircle`. -/
theorem sliceCoordProj_and_lssotEmbedding_stiefelTwoNegId_ne :
    sliceCoordProj stiefelTwoNegId defaultCirclePoint ≠ defaultCirclePoint ∧
      lssotEmbedding (Measure.dirac defaultCirclePoint) defaultCirclePoint stiefelTwoNegId ≠
        lssotEmbedding (Measure.dirac defaultCirclePoint) defaultCirclePoint stiefelTwoId ∧
      (lssotEmbedding (Measure.dirac defaultCirclePoint) defaultCirclePoint stiefelTwoNegId :
          UnitAddCircle) ≠
        (lssotEmbedding (Measure.dirac defaultCirclePoint) defaultCirclePoint stiefelTwoId :
          UnitAddCircle) := by
  have htr_id : sliceTransposeApply stiefelTwoId
      (defaultCirclePoint : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;>
      simp [sliceTransposeApply_def, coe_defaultCirclePoint, EuclideanSpace.inner_single_left]
  have htr_neg : sliceTransposeApply stiefelTwoNegId
      (defaultCirclePoint : EuclideanSpace ℝ (Fin 2)) = -EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp [sliceTransposeApply_def, coe_defaultCirclePoint, inner_neg_left,
      EuclideanSpace.inner_single_left]
  have hproj_id : sliceCoordProj stiefelTwoId defaultCirclePoint = defaultCirclePoint := by
    have hne : sliceTransposeApply stiefelTwoId
        (defaultCirclePoint : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
      rw [htr_id]; intro h0; simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    ext i; rw [coe_sliceCoordProj_of_ne_zero hne, htr_id,
      show ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 by simp,
      inv_one, one_smul, coe_defaultCirclePoint]
  let negPoint : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨-EuclideanSpace.single 0 1, by simp⟩
  have hproj_neg : sliceCoordProj stiefelTwoNegId defaultCirclePoint = negPoint := by
    have hne : sliceTransposeApply stiefelTwoNegId
        (defaultCirclePoint : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
      rw [htr_neg]; intro h0; simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    ext i; rw [coe_sliceCoordProj_of_ne_zero hne, htr_neg,
      show ‖-(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 by simp,
      inv_one, one_smul]
  have hne_proj : sliceCoordProj stiefelTwoNegId defaultCirclePoint ≠ defaultCirclePoint := by
    rw [hproj_neg]; intro heq
    have h0 := congrArg (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (z : EuclideanSpace ℝ (Fin 2)) 0) heq
    simp [negPoint] at h0; linarith
  have hang_id : angleParam defaultCirclePoint = 0 := by
    rw [show defaultCirclePoint = unitCircleHomeomorph ((0 : ℝ) : UnitAddCircle) by
      ext i; rw [coe_defaultCirclePoint, unitCircleHomeomorph_coe_apply, mul_zero, Real.cos_zero,
        Real.sin_zero]; fin_cases i <;> simp,
      angleParam_unitCircleHomeomorph_coe ⟨le_rfl, zero_lt_one⟩]
  have hang_neg : angleParam negPoint = 1 / 2 := by
    rw [show negPoint = unitCircleHomeomorph ((1 / 2 : ℝ) : UnitAddCircle) by
      ext i; change (-EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) i = _
      rw [unitCircleHomeomorph_coe_apply, show 2 * π * (1 / 2 : ℝ) = π by ring, Real.cos_pi,
        Real.sin_pi]; fin_cases i <;> simp,
      angleParam_unitCircleHomeomorph_coe ⟨by norm_num, by norm_num⟩]
  have hemb_id : lssotEmbedding (Measure.dirac defaultCirclePoint)
      defaultCirclePoint stiefelTwoId = 0 := by
    rw [lssotEmbedding_apply, slicePushforward_def,
      Measure.map_dirac' (measurable_sliceCoordProj _), hproj_id, hang_id, circularMean_def,
      angleMeasure_def, Measure.map_dirac' measurable_angleParam, hang_id, integral_dirac,
      sub_zero, zero_add, circularQuantile_dirac_half, hang_id]
  have hemb_neg : lssotEmbedding (Measure.dirac defaultCirclePoint)
      defaultCirclePoint stiefelTwoNegId = 1 / 2 := by
    rw [lssotEmbedding_apply, slicePushforward_def,
      Measure.map_dirac' (measurable_sliceCoordProj _), hproj_neg, hang_neg, circularMean_def,
      angleMeasure_def, Measure.map_dirac' measurable_angleParam, hang_neg, integral_dirac,
      sub_self, zero_add, circularQuantile_dirac_half, hang_neg]
  refine ⟨hne_proj, by rw [hemb_neg, hemb_id]; norm_num, ?_⟩
  rw [hemb_neg, hemb_id]; intro hcoe
  have hd := congrArg (fun z : UnitAddCircle ↦ dist z (0 : UnitAddCircle)) hcoe
  rw [show ((0 : ℝ) : UnitAddCircle) = (0 : UnitAddCircle) by simp, dist_self,
    show (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) by simp,
    dist_coe_unitAddCircle_eq_circleDist ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩,
    circleDist_apply] at hd
  norm_num at hd

end Papers.arxiv_2411_06055

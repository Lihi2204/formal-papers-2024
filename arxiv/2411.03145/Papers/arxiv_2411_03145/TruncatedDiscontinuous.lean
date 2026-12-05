module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Absolutely Continuous
   Representing Measures of Moment Sequences with an Emphasis on the Regularity of the
   Densities", arXiv:2411.03145v1, https://arxiv.org/abs/2411.03145. Original paper copyright
   (c) 2024 Philipp J. di Dio, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2411_03145.TruncatedMoments

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Density
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Discontinuous Test-Space Obstruction and Augmented-Measure Resolution

Formalizes Section 2 (`\label{exm:discontinuous}`, ll. 305–327) and the Section 2.4 augmented
reference measure resolution (`\mu = \lambda + \delta_1`, ll. 420–430) of Philipp J. di Dio,
*"Absolutely Continuous Representing Measures of Moment Sequences with an Emphasis on the
Regularity of the Densities"* (`arXiv:2411.03145v1`), proved under standard Lean axioms.

## Main declarations

* Discontinuous obstruction: `DiscontDom`, `discontLebesgue`, `discontF0`, `discontF1`,
  `discontF2`, `discontSubspace`, `finrank_discontSubspace`, `measurable_coe_discontSubspace`,
  `tendsto_integral_discontF2_gaussian`, `not_exists_l1_diracApproxFamily_discontSubspace`,
  `discontInteriorMeasure`, `discontInteriorFunctional`,
  `discontInteriorFunctional_mem_interior`, `not_exists_l1_density_discontInteriorFunctional`,
  `not_exists_continuous_density_discontInteriorFunctional`.
* Augmented-measure resolution: `discontAugmentedMeasure`, `discontAugmentedApproxDensity`,
  `discontAugmentedApproxMeasure`, `hasL1DensityFamily_discontAugmentedApproxMeasure`,
  `isDiracApproxFamily_discontAugmentedApproxMeasure`,
  `exists_smooth_density_discontAugmentedMeasure`.

## Source correspondence (`main.tex`)

`\label{exm:discontinuous}` (ll. 305–327) and Sec. 2.4 (ll. 420–430).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2411_03145

open MeasureTheory Filter Function Metric Set Topology
open scoped ENNReal NNReal ContDiff

private noncomputable def natIooSeq (m : ℕ) : Set.Ioo (0 : ℝ) 1 :=
  ⟨1 / (m + 2 : ℝ), ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩⟩
private lemma tendsto_natIooSeq : Tendsto (fun m : ℕ ↦ (natIooSeq m : ℝ)) atTop (𝓝 0) :=
  ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
    fun m ↦ by dsimp [natIooSeq]; push_cast; ring
private lemma integrable_withDensity_ofReal_iff' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ρ : α → ℝ} (hρ_aem : AEMeasurable ρ μ) (hρ₀ : ∀ x, 0 ≤ ρ x) {g : α → ℝ} :
    Integrable g (μ.withDensity fun x ↦ ENNReal.ofReal (ρ x)) ↔
      Integrable (fun x ↦ g x * ρ x) μ :=
  (TauCeti.Probability.integrable_withDensity_ofReal_iff hρ_aem (.of_forall hρ₀)).trans
    (integrable_congr (.of_forall fun _ ↦ by simp [smul_eq_mul, mul_comm]))
private lemma integral_withDensity_ofReal' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ρ : α → ℝ} (hρ_aem : AEMeasurable ρ μ) (hρ₀ : ∀ x, 0 ≤ ρ x) (g : α → ℝ) :
    (∫ x, g x ∂μ.withDensity fun x ↦ ENNReal.ofReal (ρ x)) = ∫ x, g x * ρ x ∂μ := by
  rw [TauCeti.Probability.integral_withDensity_ofReal hρ_aem (.of_forall hρ₀)]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp [smul_eq_mul, mul_comm])

/-! ### 2. Discontinuous Test-Space Obstruction -/
section DiscontinuousExample
/-- The compact interval domain `[0, 2]` as a subtype of `ℝ`. -/
abbrev DiscontDom : Type := Set.Icc (0 : ℝ) 2
/-- Subspace Lebesgue measure on `DiscontDom = [0, 2]`. -/
noncomputable def discontLebesgue : Measure DiscontDom := Measure.comap Subtype.val volume
theorem discontLebesgue_def :
    discontLebesgue = Measure.comap (Subtype.val : DiscontDom → ℝ) volume := by rfl
private lemma measurableEmbedding_discontDom :
    MeasurableEmbedding (Subtype.val : DiscontDom → ℝ) :=
  MeasurableEmbedding.subtype_coe isClosed_Icc.measurableSet
@[simp, grind =] theorem discontLebesgue_singleton (x : DiscontDom) :
    discontLebesgue {x} = 0 := by
  rw [discontLebesgue_def, measurableEmbedding_discontDom.comap_apply, Set.image_singleton,
    Real.volume_singleton]
private lemma integral_discontLebesgue_eq (g : ℝ → ℝ) :
    (∫ x : DiscontDom, g x.1 ∂discontLebesgue) = ∫ y in Set.Icc (0 : ℝ) 2, g y := by
  rw [← measurableEmbedding_discontDom.integral_map g, discontLebesgue_def,
    measurableEmbedding_discontDom.map_comap, Subtype.range_val]
private lemma integral_pow_discontLebesgue (k : ℕ) :
    (∫ x : DiscontDom, x.1 ^ k ∂discontLebesgue) = 2 ^ (k + 1) / (k + 1 : ℝ) := by
  rw [integral_discontLebesgue_eq (fun y ↦ y ^ k), MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), integral_pow]; norm_num
/-- First generator `f₀(x) = 1` on `[0, 2]`. -/
def discontF0 : DiscontDom → ℝ := fun _ ↦ 1
/-- Second generator `f₁(x) = x` on `[0, 2]`. -/
def discontF1 : DiscontDom → ℝ := fun x ↦ x.1
/-- Third generator `f₂(x) = -1` at `x = 1` and `x²` for `x ∈ [0, 2] \ {1}`. -/
noncomputable def discontF2 : DiscontDom → ℝ := fun x ↦ if x.1 = 1 then -1 else x.1 ^ 2
theorem discontF0_def : discontF0 = fun _ : DiscontDom ↦ (1 : ℝ) := by rfl
theorem discontF1_def : discontF1 = fun x : DiscontDom ↦ x.1 := by rfl
theorem discontF2_def :
    discontF2 = fun x : DiscontDom ↦ if x.1 = 1 then (-1 : ℝ) else x.1 ^ 2 := by rfl
@[simp, grind =] theorem discontF0_apply (x : DiscontDom) : discontF0 x = 1 := by rfl
@[simp, grind =] theorem discontF1_apply (x : DiscontDom) : discontF1 x = x.1 := by rfl
@[simp, grind =] theorem discontF2_apply (x : DiscontDom) :
    discontF2 x = if x.1 = 1 then -1 else x.1 ^ 2 := by rfl
/-- The `3`-dimensional subspace `span {f₀, f₁, f₂}` on `[0, 2]`. -/
noncomputable def discontSubspace : Submodule ℝ (DiscontDom → ℝ) :=
  Submodule.span ℝ {discontF0, discontF1, discontF2}
theorem discontSubspace_def :
    discontSubspace = Submodule.span ℝ {discontF0, discontF1, discontF2} := by rfl
@[simp, grind =] theorem mem_discontSubspace_iff {f : DiscontDom → ℝ} :
    f ∈ discontSubspace ↔ f ∈ Submodule.span ℝ {discontF0, discontF1, discontF2} := by
  rw [discontSubspace_def]
instance instFiniteDimensionalDiscontSubspace : FiniteDimensional ℝ discontSubspace := by
  rw [discontSubspace_def]; exact FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
private def discontPt0 : DiscontDom := ⟨0, by norm_num⟩
private def discontPt1 : DiscontDom := ⟨1, by norm_num⟩
private def discontPt2 : DiscontDom := ⟨2, by norm_num⟩
/-- `discontSubspace` has dimension `3` over `ℝ`. -/
theorem finrank_discontSubspace : Module.finrank ℝ discontSubspace = 3 := by
  have hli : LinearIndependent ℝ ![discontF0, discontF1, discontF2] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 := congr_fun hc discontPt0; have h1 := congr_fun hc discontPt1
    have h2 := congr_fun hc discontPt2
    simp [Fin.sum_univ_three, discontPt0, discontPt1, discontPt2] at h0 h1 h2
    intro i; fin_cases i <;> dsimp <;> linarith
  have hr :
      Set.range ![discontF0, discontF1, discontF2] = {discontF0, discontF1, discontF2} := by
    ext g; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp,
      by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
  rw [discontSubspace_def, ← hr, finrank_span_eq_card hli, Fintype.card_fin]
private lemma exists_coords_mem_discontSubspace {g : DiscontDom → ℝ} (hg : g ∈ discontSubspace) :
    ∃ a₀ a₁ a₂ : ℝ, g = a₀ • discontF0 + a₁ • discontF1 + a₂ • discontF2 := by
  rw [mem_discontSubspace_iff] at hg; induction hg using Submodule.span_induction with
  | mem _ hh => rcases hh with rfl | rfl | rfl
                exacts [⟨1, 0, 0, by simp⟩, ⟨0, 1, 0, by simp⟩, ⟨0, 0, 1, by simp⟩]
  | zero => exact ⟨0, 0, 0, by simp⟩
  | add _ _ _ _ ih1 ih2 =>
    rcases ih1 with ⟨a₀, a₁, a₂, rfl⟩; rcases ih2 with ⟨b₀, b₁, b₂, rfl⟩
    exact ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂,
      by ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  | smul c _ _ ih =>
    rcases ih with ⟨a₀, a₁, a₂, rfl⟩
    exact ⟨c * a₀, c * a₁, c * a₂,
      by ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
/-- Every function in `discontSubspace` is measurable on `DiscontDom`. -/
theorem measurable_coe_discontSubspace (f : discontSubspace) :
    Measurable (f : DiscontDom → ℝ) := by
  obtain ⟨a₀, a₁, a₂, hf⟩ := exists_coords_mem_discontSubspace f.2
  rw [hf, discontF0_def, discontF1_def, discontF2_def]
  exact ((measurable_const.smul measurable_const).add (measurable_const.smul
    measurable_subtype_coe)).add (measurable_const.smul (Measurable.ite
      (measurable_subtype_coe (measurableSet_singleton (1 : ℝ)))
      measurable_const (measurable_subtype_coe.pow_const 2)))
private lemma bounded_coe_discontSubspace (f : discontSubspace) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : DiscontDom, |(f : DiscontDom → ℝ) x| ≤ M := by
  obtain ⟨a₀, a₁, a₂, hf⟩ := exists_coords_mem_discontSubspace f.2
  refine ⟨|a₀| + 2 * |a₁| + 4 * |a₂|, by positivity, fun x ↦ ?_⟩
  have h2 : |discontF2 x| ≤ 4 := by
    rw [discontF2_apply]; split_ifs
    exacts [by norm_num, by rw [abs_of_nonneg (sq_nonneg x.1)]; nlinarith [x.2.1, x.2.2]]
  have h1 : |x.1| ≤ 2 := by rw [abs_of_nonneg x.2.1]; exact x.2.2
  rw [show (f : DiscontDom → ℝ) x = a₀ + a₁ * x.1 + a₂ * discontF2 x by simp [hf, smul_eq_mul]]
  have htri : |a₀ + a₁ * x.1 + a₂ * discontF2 x| ≤ |a₀| + |a₁ * x.1| + |a₂ * discontF2 x| := by
    linarith [abs_add_le (a₀ + a₁ * x.1) (a₂ * discontF2 x), abs_add_le a₀ (a₁ * x.1)]
  rw [abs_mul, abs_mul] at htri; nlinarith [abs_nonneg a₁, abs_nonneg a₂]
/-- Failure of Gaussian Dirac approximation at `x = 1` for `f₂`. -/
theorem tendsto_integral_discontF2_gaussian :
    Tendsto (fun σ : ℝ ↦ ∫ y in Set.Icc (0 : ℝ) 2,
      (if y = 1 then (-1 : ℝ) else y ^ 2) * gaussianApproxDensity σ 1 y) (𝓝[>] 0) (𝓝 1) := by
  let g : ℝ → ℝ := (Set.Icc (0 : ℝ) 2).indicator fun z ↦ z ^ 2
  have hg_bd : ∀ y : ℝ, |g y| ≤ 4 := fun y ↦ by
    by_cases hy : y ∈ Set.Icc (0 : ℝ) 2
    · dsimp [g]; rw [Set.indicator_of_mem hy, abs_of_nonneg (sq_nonneg y)]
      nlinarith [hy.1, hy.2]
    · simp [g, hy]
  have hg_cont : ContinuousAt g 1 := ((continuous_pow 2).continuousAt).congr (by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
      with z hz; exact (Set.indicator_of_mem (Set.Ioo_subset_Icc_self hz) _).symm)
  have hlim := tendsto_integral_mul_gaussianApproxDensity_of_continuousAt (g := g)
    ((measurable_id.pow_const 2).indicator measurableSet_Icc) hg_bd hg_cont
  rw [show g 1 = 1 by simp [g]] at hlim; refine hlim.congr' (.of_forall fun σ ↦ ?_)
  change (∫ y : ℝ, g y * gaussianApproxDensity σ 1 y) =
    ∫ y in Set.Icc (0 : ℝ) 2, (if y = 1 then (-1 : ℝ) else y ^ 2) * gaussianApproxDensity σ 1 y
  rw [← integral_indicator measurableSet_Icc]; refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := (1 : ℝ)))] with y (hy : y ≠ 1)
  by_cases hI : y ∈ Set.Icc (0 : ℝ) 2 <;> simp [g, hI, hy]
/-- `discontSubspace` admits no `L¹(discontLebesgue)` Dirac-approximating family. -/
theorem not_exists_l1_diracApproxFamily_discontSubspace :
    ¬∃ (Λ : Type*) (δ : Λ → DiscontDom → Measure DiscontDom),
      IsDiracApproxFamily (discontSubspace : Set (DiscontDom → ℝ)) δ ∧
        HasL1DensityFamily discontLebesgue δ := by
  rintro ⟨Λ, δ, hδ, hl1⟩
  let g : DiscontDom → ℝ := discontF2 - (2 : ℝ) • discontF1 + discontF0
  have hg_mem : g ∈ discontSubspace := mem_discontSubspace_iff.mpr (Submodule.add_mem _
    (Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.smul_mem _ _
      (Submodule.subset_span (by simp)))) (Submodule.subset_span (by simp)))
  obtain ⟨σSeq, hσ⟩ := isDiracApproxFamily_iff.mp hδ discontPt1
  have hge0 : 0 ≤ g discontPt1 := ge_of_tendsto' (hσ g hg_mem).2 fun i ↦ by
    obtain ⟨ρ, _, _, hδ_eq⟩ := hasL1DensityFamily_iff.mp hl1 (σSeq i) discontPt1; rw [hδ_eq]
    have hnull : (discontLebesgue.withDensity fun y ↦ ENNReal.ofReal (ρ y)) {discontPt1} = 0 := by
      rw [withDensity_apply _ (measurableSet_singleton _),
        setLIntegral_measure_zero _ _ (discontLebesgue_singleton _)]
    refine integral_nonneg_of_ae ?_; filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
    change 0 ≤ discontF2 y - 2 * discontF1 y + discontF0 y
    simp only [discontF2_apply, discontF1_apply, discontF0_apply,
      show y.1 ≠ 1 from fun h ↦ hy (Subtype.ext h), ↓reduceIte]
    nlinarith [sq_nonneg (y.1 - 1)]
  have hg1 : g discontPt1 = -2 := by
    change discontF2 discontPt1 - 2 * discontF1 discontPt1 + discontF0 discontPt1 = -2
    simp [discontPt1]; ring
  linarith
private instance instIsFiniteMeasureDiscontLebesgue : IsFiniteMeasure discontLebesgue := by
  refine ⟨?_⟩; rw [discontLebesgue_def, measurableEmbedding_discontDom.comap_apply,
    Set.image_univ, Subtype.range_val, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top
/-- Every function in `discontSubspace` is integrable with respect to `discontLebesgue`. -/
theorem integrable_discontSubspace_discontLebesgue (f : discontSubspace) :
    Integrable (f : DiscontDom → ℝ) discontLebesgue := by
  obtain ⟨M, _, hM⟩ := bounded_coe_discontSubspace f
  exact Integrable.of_bound (measurable_coe_discontSubspace f).aestronglyMeasurable M
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)
/-- The measure `λ + (8 / 3) δ₁` on `DiscontDom = [0, 2]`. -/
noncomputable def discontInteriorMeasure : Measure DiscontDom :=
  discontLebesgue + ENNReal.ofReal (8 / 3 : ℝ) • Measure.dirac ⟨1, by norm_num⟩
theorem discontInteriorMeasure_def : discontInteriorMeasure =
    discontLebesgue + ENNReal.ofReal (8 / 3 : ℝ) • Measure.dirac ⟨1, by norm_num⟩ := by rfl
private lemma integrable_discontSubspace_discontInteriorMeasure (f : discontSubspace) :
    Integrable (f : DiscontDom → ℝ) discontInteriorMeasure :=
  discontInteriorMeasure_def ▸ (integrable_discontSubspace_discontLebesgue f).add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
/-- The truncated moment functional on `discontSubspace` represented by `λ + (8 / 3) δ₁`. -/
noncomputable def discontInteriorFunctional : Module.Dual ℝ discontSubspace where
  toFun f := ∫ x, (f : DiscontDom → ℝ) x ∂discontInteriorMeasure
  map_add' f g := integral_add (integrable_discontSubspace_discontInteriorMeasure f)
    (integrable_discontSubspace_discontInteriorMeasure g)
  map_smul' c f := integral_smul c (f : DiscontDom → ℝ)
theorem discontInteriorFunctional_def (f : discontSubspace) :
    discontInteriorFunctional f = ∫ x, (f : DiscontDom → ℝ) x ∂discontInteriorMeasure := by rfl
@[simp, grind =] theorem discontInteriorFunctional_apply (f : discontSubspace) :
    discontInteriorFunctional f = ∫ x, (f : DiscontDom → ℝ) x ∂discontInteriorMeasure := by rfl
private def discontGen0 : discontSubspace :=
  ⟨discontF0, mem_discontSubspace_iff.mpr (Submodule.subset_span (by simp))⟩
private def discontGen1 : discontSubspace :=
  ⟨discontF1, mem_discontSubspace_iff.mpr (Submodule.subset_span (by simp))⟩
private noncomputable def discontGen2 : discontSubspace :=
  ⟨discontF2, mem_discontSubspace_iff.mpr (Submodule.subset_span (by simp))⟩
private lemma discontInteriorFunctional_gen :
    discontInteriorFunctional discontGen0 = 14 / 3 ∧
      discontInteriorFunctional discontGen1 = 14 / 3 ∧
      discontInteriorFunctional discontGen2 = 0 := by
  have eval_lhs : ∀ h : discontSubspace, discontInteriorFunctional h =
      (∫ x, (h : DiscontDom → ℝ) x ∂discontLebesgue) +
        (8 / 3 : ℝ) * (h : DiscontDom → ℝ) discontPt1 := fun h ↦ by
    rw [discontInteriorFunctional_apply, discontInteriorMeasure_def, integral_add_measure
      (integrable_discontSubspace_discontLebesgue h) ((integrable_dirac eNorm_lt_top).smul_measure
        ENNReal.ofReal_ne_top), integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num), integral_dirac, smul_eq_mul]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_lhs, show (∫ x, (discontGen0 : DiscontDom → ℝ) x ∂discontLebesgue) = 2 by
      simpa [discontGen0] using integral_pow_discontLebesgue 0]
    simp [discontGen0, discontPt1]; norm_num
  · rw [eval_lhs, show (∫ x, (discontGen1 : DiscontDom → ℝ) x ∂discontLebesgue) = 2 by
      have h1 := integral_pow_discontLebesgue 1; norm_num at h1; simpa [discontGen1] using h1]
    simp [discontGen1, discontPt1]; norm_num
  · rw [eval_lhs]
    have hae : (discontGen2 : DiscontDom → ℝ) =ᵐ[discontLebesgue] fun x ↦ x.1 ^ 2 := by
      filter_upwards [compl_mem_ae_iff.mpr (discontLebesgue_singleton discontPt1)] with x hx
      simp [discontGen2, show x.1 ≠ 1 from fun h ↦ hx (Subtype.ext h)]
    rw [integral_congr_ae hae, integral_pow_discontLebesgue 2]
    simp [discontGen2, discontPt1]; norm_num
/-- `discontInteriorFunctional` belongs to `interior (truncatedMomentCone discontSubspace)`. -/
theorem discontInteriorFunctional_mem_interior :
    discontInteriorFunctional ∈ interior (truncatedMomentCone discontSubspace) := by
  let e : Fin 3 → Module.Dual ℝ discontSubspace := ![truncatedEvalDual discontSubspace discontPt0,
    truncatedEvalDual discontSubspace discontPt1, truncatedEvalDual discontSubspace discontPt2]
  have hli : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hf0 := congr($hc discontGen0); have hf1 := congr($hc discontGen1)
    have hf2 := congr($hc discontGen2)
    simp [e, Fin.sum_univ_three, discontGen0, discontGen1, discontGen2, discontPt0, discontPt1,
      discontPt2] at hf0 hf1 hf2
    intro i; fin_cases i <;> dsimp <;> linarith
  let b : Module.Basis (Fin 3) ℝ (Module.Dual ℝ discontSubspace) :=
    basisOfLinearIndependentOfCardEqFinrank hli
      (by rw [Fintype.card_fin, Subspace.dual_finrank_eq, finrank_discontSubspace])
  let φ := TauCeti.ModuleTopology.equivFunHomeomorph b
  have heq : discontInteriorFunctional =
      (7 / 9 : ℝ) • e 0 + (28 / 9 : ℝ) • e 1 + (7 / 9 : ℝ) • e 2 := by
    obtain ⟨h0, h1, h2⟩ := discontInteriorFunctional_gen
    ext f; obtain ⟨a₀, a₁, a₂, hf⟩ := exists_coords_mem_discontSubspace f.2
    rw [show f = a₀ • discontGen0 + a₁ • discontGen1 + a₂ • discontGen2 from Subtype.ext hf,
      map_add, map_add, map_smul, map_smul, map_smul, h0, h1, h2]
    simp [e, discontGen0, discontGen1, discontGen2, discontPt0, discontPt1, discontPt2]; ring
  let α₀ : Fin 3 → ℝ := ![7 / 9, 28 / 9, 7 / 9]
  refine mem_interior.mpr ⟨φ.symm '' (Set.pi Set.univ fun _ ↦ Set.Ioi (0 : ℝ)), ?_,
    φ.symm.isOpenMap _ (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi), α₀,
    fun i _ ↦ by fin_cases i <;> dsimp [α₀] <;> norm_num, ?_⟩
  · rintro _ ⟨α, hα, rfl⟩
    rw [TauCeti.ModuleTopology.equivFunHomeomorph_symm_apply, Module.Basis.equivFun_symm_apply]
    refine sum_smul_mem_truncatedMomentCone Finset.univ (fun i _ ↦ (hα i (Set.mem_univ i)).le)
      fun i _ ↦ ?_
    simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    fin_cases i <;> exact truncatedEvalDual_mem_truncatedMomentCone_of_measurableSingleton _ _
  · rw [TauCeti.ModuleTopology.equivFunHomeomorph_symm_apply, Module.Basis.equivFun_symm_apply,
      Fin.sum_univ_three, heq]; simp [b, α₀, add_assoc]
/-- `discontInteriorFunctional` has no nonnegative `L¹(discontLebesgue)` density on `[0, 2]`. -/
theorem not_exists_l1_density_discontInteriorFunctional :
    ¬∃ ρ : DiscontDom → ℝ, (∀ x, 0 ≤ ρ x) ∧ Integrable ρ discontLebesgue ∧
      ∀ f : discontSubspace,
        discontInteriorFunctional f = ∫ x, (f : DiscontDom → ℝ) x * ρ x ∂discontLebesgue := by
  rintro ⟨ρ, hρ₀, hρ_int, hrep⟩; obtain ⟨_, _, hL2⟩ := discontInteriorFunctional_gen
  have hae_sq : (fun x : DiscontDom ↦ (discontGen2 : DiscontDom → ℝ) x * ρ x) =ᵐ[discontLebesgue]
      fun x : DiscontDom ↦ x.1 ^ 2 * ρ x := by
    filter_upwards [compl_mem_ae_iff.mpr (discontLebesgue_singleton discontPt1)] with x hx
    simp [discontGen2, show x.1 ≠ 1 from fun h ↦ hx (Subtype.ext h)]
  have hsq_int : Integrable (fun x : DiscontDom ↦ x.1 ^ 2 * ρ x) discontLebesgue :=
    (hρ_int.const_mul 4).mono' ((measurable_subtype_coe.pow_const 2).aestronglyMeasurable.mul
      hρ_int.1) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg x.1) (hρ₀ x))]
        exact mul_le_mul_of_nonneg_right (by nlinarith [x.2.1, x.2.2]) (hρ₀ x))
  have hae_zero : (fun x : DiscontDom ↦ x.1 ^ 2 * ρ x) =ᵐ[discontLebesgue] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_nonneg (sq_nonneg x.1) (hρ₀ x)) hsq_int).mp
      (by rw [← integral_congr_ae hae_sq, ← hrep discontGen2, hL2])
  have hρ_ae : ρ =ᵐ[discontLebesgue] 0 := by
    filter_upwards [hae_zero, compl_mem_ae_iff.mpr (discontLebesgue_singleton discontPt0)] with
      x hx0 hx_ne0
    exact (mul_eq_zero.mp hx0).resolve_left (pow_ne_zero 2 fun h ↦ hx_ne0 (Subtype.ext h))
  have hint0 :
      (∫ x : DiscontDom, (discontGen0 : DiscontDom → ℝ) x * ρ x ∂discontLebesgue) = 0 :=
    (integral_congr_ae (hρ_ae.mono fun x hx ↦ by simp [discontGen0, hx])).trans (integral_zero _ _)
  linarith [discontInteriorFunctional_gen.1, hrep discontGen0]
/-- Continuous-density specialization of `not_exists_l1_density_discontInteriorFunctional`. -/
theorem not_exists_continuous_density_discontInteriorFunctional :
    ¬∃ ρ : C(DiscontDom, ℝ), (∀ x, 0 ≤ ρ x) ∧ ∀ f : discontSubspace,
      discontInteriorFunctional f = ∫ x, (f : DiscontDom → ℝ) x * ρ x ∂discontLebesgue :=
  fun ⟨ρ, hρ₀, hrep⟩ ↦ not_exists_l1_density_discontInteriorFunctional
    ⟨ρ, hρ₀, ρ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace ρ),
      hrep⟩
end DiscontinuousExample

/-! ### 5. Augmented-Measure Resolution for the Discontinuous Subspace -/
section AugmentedMeasureResolution
/-- The augmented reference measure `μ = λ + δ₁` on `DiscontDom = [0, 2]`. -/
noncomputable def discontAugmentedMeasure : Measure DiscontDom :=
  discontLebesgue + Measure.dirac ⟨1, by norm_num⟩
theorem discontAugmentedMeasure_def :
    discontAugmentedMeasure = discontLebesgue + Measure.dirac ⟨1, by norm_num⟩ := by rfl
private instance instIsFiniteMeasureDiscontAugmented :
    IsFiniteMeasure discontAugmentedMeasure := by
  rw [discontAugmentedMeasure_def]; infer_instance
private noncomputable def discontShiftedRadius (ε : Set.Ioo (0 : ℝ) 1) (x : DiscontDom) : ℝ :=
  min (ε.1 / 4) (|x.1 - 1| / 4)
private noncomputable def discontShiftedCenter (ε : Set.Ioo (0 : ℝ) 1) (x : DiscontDom) : ℝ :=
  if x.1 < 1 then x.1 + discontShiftedRadius ε x else x.1 - discontShiftedRadius ε x
private noncomputable def discontShiftedBump (ε : Set.Ioo (0 : ℝ) 1) (x : DiscontDom)
    (hx : x.1 ≠ 1) : ContDiffBump (discontShiftedCenter ε x) :=
  have hr : 0 < discontShiftedRadius ε x :=
    lt_min (by linarith [ε.2.1]) (div_pos (abs_pos.mpr (sub_ne_zero.mpr hx)) (by norm_num))
  ContDiffBump.mk (discontShiftedRadius ε x / 2) (discontShiftedRadius ε x)
    (half_pos hr) (half_lt_self hr)
/-- Smooth compactly supported kernel family on `ℝ` adapted to `μ = λ + δ₁` on `[0, 2]`. -/
noncomputable def discontAugmentedApproxDensity (ε : Set.Ioo (0 : ℝ) 1) (x : DiscontDom) :
    ℝ → ℝ :=
  if h : x.1 = 1 then
    (ContDiffBump.mk (c := (1 : ℝ)) (ε.1 / 4) (ε.1 / 2)
      (by linarith [ε.2.1]) (by linarith [ε.2.1]) : ContDiffBump (1 : ℝ))
  else (discontShiftedBump ε x h).normed volume
/-- Pointwise nonnegativity of `discontAugmentedApproxDensity`. -/
theorem discontAugmentedApproxDensity_nonneg (ε : Set.Ioo (0 : ℝ) 1) (x : DiscontDom) (z : ℝ) :
    0 ≤ discontAugmentedApproxDensity ε x z := by
  dsimp only [discontAugmentedApproxDensity]; split_ifs
  exacts [ContDiffBump.nonneg _, ContDiffBump.nonneg_normed _ z]
/-- `C^∞(ℝ)` smoothness of `discontAugmentedApproxDensity ε x`. -/
theorem contDiff_discontAugmentedApproxDensity (ε : Set.Ioo (0 : ℝ) 1) (x : DiscontDom) :
    ContDiff ℝ ∞ (discontAugmentedApproxDensity ε x) := by
  dsimp only [discontAugmentedApproxDensity]; split_ifs
  exacts [ContDiffBump.contDiff _ (n := ⊤), ContDiffBump.contDiff_normed _ (n := ⊤)]
/-- Compact support of `discontAugmentedApproxDensity ε x` on `ℝ`. -/
theorem hasCompactSupport_discontAugmentedApproxDensity (ε : Set.Ioo (0 : ℝ) 1) (x : DiscontDom) :
    HasCompactSupport (discontAugmentedApproxDensity ε x) := by
  dsimp only [discontAugmentedApproxDensity]; split_ifs
  exacts [ContDiffBump.hasCompactSupport _, ContDiffBump.hasCompactSupport_normed _]
/-- Measure family `dδ_{ε, x} = f_{ε, x} d(λ + δ₁)` on `DiscontDom = [0, 2]`. -/
noncomputable def discontAugmentedApproxMeasure (ε : Set.Ioo (0 : ℝ) 1) (x : DiscontDom) :
    Measure DiscontDom :=
  discontAugmentedMeasure.withDensity fun y ↦
    ENNReal.ofReal (discontAugmentedApproxDensity ε x y.1)
theorem discontAugmentedApproxMeasure_def : discontAugmentedApproxMeasure =
    fun (ε : Set.Ioo (0 : ℝ) 1) (x : DiscontDom) ↦ discontAugmentedMeasure.withDensity fun y ↦
      ENNReal.ofReal (discontAugmentedApproxDensity ε x y.1) := by rfl
@[simp, grind =] theorem discontAugmentedApproxMeasure_apply (ε : Set.Ioo (0 : ℝ) 1)
    (x : DiscontDom) : discontAugmentedApproxMeasure ε x =
      discontAugmentedMeasure.withDensity fun y ↦
        ENNReal.ofReal (discontAugmentedApproxDensity ε x y.1) := by rfl
private lemma integrable_discontAugmentedApproxDensity (ε : Set.Ioo (0 : ℝ) 1) (x : DiscontDom) :
    Integrable (fun y : DiscontDom ↦ discontAugmentedApproxDensity ε x y.1)
      discontAugmentedMeasure :=
  ((contDiff_discontAugmentedApproxDensity ε x).continuous.comp
    continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
/-- `discontAugmentedApproxMeasure` has nonnegative `L¹(λ + δ₁)` densities on `[0, 2]`. -/
theorem hasL1DensityFamily_discontAugmentedApproxMeasure :
    HasL1DensityFamily discontAugmentedMeasure discontAugmentedApproxMeasure :=
  hasL1DensityFamily_iff.mpr fun ε x ↦
    ⟨fun y ↦ discontAugmentedApproxDensity ε x y.1,
      fun y ↦ discontAugmentedApproxDensity_nonneg ε x y.1,
      integrable_discontAugmentedApproxDensity ε x, rfl⟩
private lemma discontShifted_supp_prop (ε : Set.Ioo (0 : ℝ) 1) {x : DiscontDom} (hx : x.1 ≠ 1)
    {z : ℝ} (hz0 : discontAugmentedApproxDensity ε x z ≠ 0) :
    z ∈ Set.Icc (0 : ℝ) 2 ∧ z ≠ 1 ∧ |z - x.1| < ε.1 := by
  let bx := discontShiftedBump ε x hx
  have hφ : discontAugmentedApproxDensity ε x = bx.normed volume :=
    dite_eq_right_of_eq_false (eq_false hx)
  have hz : z ∈ Metric.ball (discontShiftedCenter ε x) (discontShiftedRadius ε x) := by
    have hmem : z ∈ Function.support (bx.normed volume) := hφ ▸ hz0
    rwa [bx.support_normed_eq] at hmem
  rw [mem_ball, Real.dist_eq, abs_lt] at hz
  have hr1 : discontShiftedRadius ε x ≤ ε.1 / 4 := min_le_left _ _
  have hr2 : discontShiftedRadius ε x ≤ |x.1 - 1| / 4 := min_le_right _ _
  rcases lt_trichotomy x.1 1 with hlt | heq | hgt
  · rw [discontShiftedCenter, ite_eq_left hlt] at hz; rw [abs_of_neg (by linarith)] at hr2
    exact ⟨⟨by linarith [x.2.1], by linarith⟩, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · exact False.elim (hx heq)
  · rw [discontShiftedCenter, ite_eq_right (not_lt.mpr hgt.le)] at hz
    rw [abs_of_pos (by linarith)] at hr2
    exact ⟨⟨by linarith, by linarith [x.2.2]⟩, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
/-- `discontAugmentedApproxMeasure` is a Dirac-approximating family for `discontSubspace`. -/
theorem isDiracApproxFamily_discontAugmentedApproxMeasure :
    IsDiracApproxFamily (discontSubspace : Set (DiscontDom → ℝ))
      discontAugmentedApproxMeasure := by
  rw [isDiracApproxFamily_iff]; intro x; refine ⟨natIooSeq, fun g hg ↦ ?_⟩
  let φ := discontAugmentedApproxDensity; let δm := discontAugmentedApproxMeasure
  obtain ⟨M, hM₀, hM⟩ := bounded_coe_discontSubspace ⟨g, hg⟩
  have hg_meas := measurable_coe_discontSubspace ⟨g, hg⟩
  have hd_cont : ∀ ε, Continuous fun y : DiscontDom ↦ φ ε x y.1 :=
    fun ε ↦ (contDiff_discontAugmentedApproxDensity ε x).continuous.comp continuous_subtype_val
  have hprod_int : ∀ (ν : Measure DiscontDom) [IsFiniteMeasure ν] (ε : Set.Ioo (0 : ℝ) 1),
      Integrable (fun y : DiscontDom ↦ g y * φ ε x y.1) ν := fun ν _ ε ↦ by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hd_cont ε).continuousOn
    refine Integrable.of_bound (hg_meas.mul (hd_cont ε).measurable).aestronglyMeasurable
      (M * max B 0) (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hM y) ((Real.norm_eq_abs _ ▸ hB y (Set.mem_univ y)).trans (le_max_left _ _))
      (abs_nonneg _) hM₀
  refine ⟨fun m ↦ (integrable_withDensity_ofReal_iff' (hd_cont _).measurable.aemeasurable
    (fun y ↦ discontAugmentedApproxDensity_nonneg _ _ y.1)).mpr
      (hprod_int discontAugmentedMeasure (natIooSeq m)), ?_⟩
  have haug_pt1 : discontAugmentedMeasure = discontLebesgue + Measure.dirac discontPt1 := by
    rw [discontAugmentedMeasure_def]; congr 2
  have hint_decomp : ∀ m : ℕ, (∫ y, g y ∂δm (natIooSeq m) x) =
      (∫ y, g y * φ (natIooSeq m) x y.1 ∂discontLebesgue) +
        g discontPt1 * φ (natIooSeq m) x 1 := fun m ↦ by
    dsimp only [δm, φ]
    rw [discontAugmentedApproxMeasure_apply, integral_withDensity_ofReal'
      (hd_cont _).measurable.aemeasurable (fun y ↦ discontAugmentedApproxDensity_nonneg _ _ y.1),
      haug_pt1, integral_add_measure (hprod_int discontLebesgue (natIooSeq m))
        (hprod_int (Measure.dirac discontPt1) (natIooSeq m)), integral_dirac]; rfl
  by_cases hx1 : x.1 = 1
  · have hlim0 : Tendsto (fun m : ℕ ↦
        ∫ y, g y * φ (natIooSeq m) x y.1 ∂discontLebesgue) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun m ↦ ?_) (by simpa using tendsto_natIooSeq.const_mul M)
      let b1 : ContDiffBump (1 : ℝ) := ContDiffBump.mk ((natIooSeq m).1 / 4) ((natIooSeq m).1 / 2)
        (by linarith [(natIooSeq m).2.1]) (by linarith [(natIooSeq m).2.1])
      have hφ_eq : φ (natIooSeq m) x = b1 := dite_eq_left_of_eq_true (eq_true hx1)
      let S := Metric.ball (1 : ℝ) ((natIooSeq m).1 / 2)
      have hpt : ∀ y : DiscontDom,
          ‖g y * φ (natIooSeq m) x y.1‖ ≤ M * S.indicator (fun _ ↦ (1 : ℝ)) y.1 := fun y ↦ by
        rw [hφ_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg b1.nonneg]
        by_cases hy : y.1 ∈ S
        · rw [Set.indicator_of_mem hy]; exact mul_le_mul (hM y) b1.le_one b1.nonneg hM₀
        · rw [b1.zero_of_le_dist (not_lt.mp (by simpa [S, mem_ball] using hy)),
            Set.indicator_of_notMem hy, mul_zero, mul_zero]
      have hind_int : Integrable (fun y : DiscontDom ↦ M * S.indicator (fun _ ↦ (1 : ℝ)) y.1)
          discontLebesgue := Integrable.of_bound (measurable_const.mul
        ((measurable_const.indicator measurableSet_ball).comp measurable_subtype_coe)
        ).aestronglyMeasurable M (.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM₀]
          by_cases hy : y.1 ∈ S <;> simp [hy, hM₀])
      have hind_val :
          (∫ y : DiscontDom, M * S.indicator (fun _ ↦ (1 : ℝ)) y.1 ∂discontLebesgue) =
            M * (natIooSeq m).1 := by
        rw [integral_const_mul, integral_discontLebesgue_eq,
          setIntegral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
          Set.inter_eq_right.mpr fun z hz ↦ by
            rw [Real.ball_eq_Ioo] at hz
            exact ⟨by linarith [(natIooSeq m).2.2, hz.1], by linarith [(natIooSeq m).2.2, hz.2]⟩,
          Measure.real, Real.volume_ball, ENNReal.toReal_ofReal (by linarith [(natIooSeq m).2.1])]
        ring
      exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
        (.of_forall fun _ ↦ norm_nonneg _) hind_int (.of_forall hpt)).trans_eq hind_val)
    have hlim_sum : Tendsto (fun m : ℕ ↦
        (∫ y, g y * φ (natIooSeq m) x y.1 ∂discontLebesgue) + g x) atTop (𝓝 (g x)) := by
      simpa using hlim0.add (tendsto_const_nhds (x := g x))
    refine hlim_sum.congr fun m ↦ ?_
    have hφ1 : φ (natIooSeq m) x 1 = 1 := by
      let b1 : ContDiffBump (1 : ℝ) := ContDiffBump.mk ((natIooSeq m).1 / 4)
        ((natIooSeq m).1 / 2) (by linarith [(natIooSeq m).2.1]) (by linarith [(natIooSeq m).2.1])
      have hφ_eq : φ (natIooSeq m) x = b1 := dite_eq_left_of_eq_true (eq_true hx1)
      rw [congrArg (fun f : ℝ → ℝ ↦ f 1) hφ_eq]
      exact b1.one_of_mem_closedBall (mem_closedBall_self b1.rIn_pos.le)
    rw [hint_decomp m, hφ1, mul_one, show discontPt1 = x from (Subtype.ext hx1).symm]
  · obtain ⟨a₀, a₁, a₂, hg_eq⟩ := exists_coords_mem_discontSubspace hg
    have hφ_eq : ∀ m,
        φ (natIooSeq m) x = (discontShiftedBump (natIooSeq m) x hx1).normed volume :=
      fun _ ↦ dite_eq_right_of_eq_false (eq_false hx1)
    have hlim_leb : Tendsto (fun m : ℕ ↦
        (∫ y, g y * φ (natIooSeq m) x y.1 ∂discontLebesgue) - g x) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun m ↦ ?_)
        (by simpa using tendsto_natIooSeq.const_mul (|a₁| + 4 * |a₂|))
      have hmass : (∫ y : DiscontDom, φ (natIooSeq m) x y.1 ∂discontLebesgue) = 1 := by
        let bx := discontShiftedBump (natIooSeq m) x hx1
        rw [integral_discontLebesgue_eq, ← integral_indicator measurableSet_Icc]
        have hind_eq : (Set.Icc (0 : ℝ) 2).indicator (φ (natIooSeq m) x) = bx.normed volume := by
          ext z; by_cases hz0 : φ (natIooSeq m) x z = 0
          · rw [← hφ_eq m]; simp [hz0]
          · rw [← hφ_eq m]; exact Set.indicator_of_mem (discontShifted_supp_prop _ hx1 hz0).1 _
        rw [hind_eq, bx.integral_normed]
      have hd_int : Integrable (fun y : DiscontDom ↦ φ (natIooSeq m) x y.1) discontLebesgue :=
        (hd_cont (natIooSeq m)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      conv_lhs => rw [show g x = ∫ y : DiscontDom, g x * φ (natIooSeq m) x y.1 ∂discontLebesgue by
          rw [integral_const_mul, hmass, mul_one],
        ← integral_sub (hprod_int discontLebesgue (natIooSeq m)) (hd_int.const_mul (g x))]
      have hpt : ∀ y : DiscontDom,
          ‖g y * φ (natIooSeq m) x y.1 - g x * φ (natIooSeq m) x y.1‖ ≤
            ((|a₁| + 4 * |a₂|) * (natIooSeq m).1) * φ (natIooSeq m) x y.1 := fun y ↦ by
        rw [← sub_mul, norm_mul, Real.norm_of_nonneg (discontAugmentedApproxDensity_nonneg _ _ _)]
        by_cases hy0 : φ (natIooSeq m) x y.1 = 0
        · change ‖g y - g x‖ * φ (natIooSeq m) x y.1 ≤
            ((|a₁| + 4 * |a₂|) * (natIooSeq m).1) * φ (natIooSeq m) x y.1
          rw [hy0, mul_zero, mul_zero]
        · obtain ⟨_, hy_ne1, hy_dist⟩ := discontShifted_supp_prop (natIooSeq m) hx1 hy0
          have hdiff : g y - g x = (y.1 - x.1) * (a₁ + a₂ * (y.1 + x.1)) := by
            simp only [hg_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, discontF0_apply,
              discontF1_apply, discontF2_apply, hy_ne1, hx1, ↓reduceIte]; ring
          have hsum_bd : |a₁ + a₂ * (y.1 + x.1)| ≤ |a₁| + 4 * |a₂| := by
            have hyx : |y.1 + x.1| ≤ 4 := by
              rw [abs_of_nonneg (by linarith [y.2.1, x.2.1])]; linarith [y.2.2, x.2.2]
            have htri : |a₁ + a₂ * (y.1 + x.1)| ≤ |a₁| + |a₂| * |y.1 + x.1| := by
              rw [← abs_mul]; exact abs_add_le _ _
            nlinarith [abs_nonneg a₂]
          refine mul_le_mul_of_nonneg_right ?_ (discontAugmentedApproxDensity_nonneg _ _ _)
          rw [Real.norm_eq_abs, hdiff, abs_mul, mul_comm (|a₁| + 4 * |a₂|)]
          exact mul_le_mul hy_dist.le hsum_bd (abs_nonneg _) (by linarith [(natIooSeq m).2.1])
      exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
        (.of_forall fun _ ↦ norm_nonneg _) (hd_int.const_mul _)
        (.of_forall hpt)).trans_eq (by rw [integral_const_mul, hmass, mul_one]))
    have hlim_add : Tendsto (fun m : ℕ ↦
        (∫ y, g y * φ (natIooSeq m) x y.1 ∂discontLebesgue) - g x + g x) atTop (𝓝 (g x)) := by
      simpa using hlim_leb.add (tendsto_const_nhds (x := g x))
    refine hlim_add.congr fun m ↦ ?_
    have hφ1 : φ (natIooSeq m) x 1 = 0 := by
      by_contra hne; exact (discontShifted_supp_prop (natIooSeq m) hx1 hne).2.1 rfl
    change (∫ y, g y * φ (natIooSeq m) x y.1 ∂discontLebesgue) - g x + g x =
      ∫ y, g y ∂δm (natIooSeq m) x
    rw [sub_add_cancel, hint_decomp m, hφ1, mul_zero, add_zero]
/-- Every `L ∈ interior (truncatedMomentCone discontSubspace)` has a `C_c^∞(ℝ)` density
relative to `μ = λ + δ₁`. -/
theorem exists_smooth_density_discontAugmentedMeasure {L : Module.Dual ℝ discontSubspace}
    (hL : L ∈ interior (truncatedMomentCone discontSubspace)) :
    ∃ ρ : ℝ → ℝ, (∀ z, 0 ≤ ρ z) ∧ ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      Integrable (fun y : DiscontDom ↦ ρ y.1) discontAugmentedMeasure ∧
      (∀ f : discontSubspace, Integrable (f : DiscontDom → ℝ)
        (discontAugmentedMeasure.withDensity fun y ↦ ENNReal.ofReal (ρ y.1))) ∧
      ∀ f : discontSubspace, L f = ∫ y, (f : DiscontDom → ℝ) y
        ∂discontAugmentedMeasure.withDensity fun y ↦ ENNReal.ofReal (ρ y.1) := by
  obtain ⟨ρ, hρ₀, hρ_s, hρ_c, hρ_int, hf_int, hrep⟩ :=
    exists_ambient_smooth_density_of_mem_interior (by norm_num : 0 < 3) finrank_discontSubspace
      (μ := discontAugmentedMeasure) Subtype.val isDiracApproxFamily_discontAugmentedApproxMeasure
      true (fun ε x ↦ ⟨discontAugmentedApproxDensity ε x,
        discontAugmentedApproxDensity_nonneg ε x, contDiff_discontAugmentedApproxDensity ε x,
        fun _ ↦ hasCompactSupport_discontAugmentedApproxDensity ε x,
        integrable_discontAugmentedApproxDensity ε x, rfl⟩) hL
  exact ⟨ρ, hρ₀, hρ_s, hρ_c rfl, hρ_int, hf_int, hrep⟩
end AugmentedMeasureResolution

end Papers.arxiv_2411_03145

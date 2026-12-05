module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saber Jafarizadeh, "Optimal Diffusion
   Processes", arXiv:2412.20934 (v1), https://arxiv.org/abs/2412.20934, DOI:
   https://doi.org/10.1109/LCSYS.2018.2843172. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Density

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Domain Intervals, Boundary Filters, Stationary Densities, and Moments

This module formalizes the real-interval, boundary-filter, and stationary-density foundations of
Saber Jafarizadeh, "Optimal Diffusion Processes" (`arXiv:2412.20934v1`,
`Diffusion_Process_ArXiv_Format.tex`, Section 2.1 and Appendix A), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Extended-real open intervals and boundary filters**: open domains $I = (x_1, x_2) \subseteq
   \mathbb{R}$ for $-\infty \le x_1 < x_2 \le \infty$ (`openInterval`), one-sided boundary filters
   (`rightFilter`, `leftFilter`), topological and measure-theoretic regularity, and fundamental
   theorem of calculus on $(x_1, x_2)$.
2. **Stationary probability densities, measures, moments, and cumulative distributions**:
   `IsStationaryDensityOn`, `stationaryMeasure`, bridges to `MeasureTheory.withDensity` and
   `ProbabilityTheory.variance`, strict interiority of the first moment $m_1 \in (x_1, x_2)$,
   strict positivity of the stationary variance $m_2 - m_1^2 > 0$, and boundary limits and
   differentiation of the cumulative distribution $\Pi(x) = \int_{x_1}^x \pi(z)\,\mathrm{d}z$.

## Main declarations

* `Papers.arxiv_2412_20934.openInterval`, `Papers.arxiv_2412_20934.rightFilter`,
  `Papers.arxiv_2412_20934.leftFilter`: extended-real open intervals $(x_1, x_2)$ and boundary
  approach filters.
* `Papers.arxiv_2412_20934.integral_openInterval_of_hasDerivAt_of_tendsto`: fundamental theorem
  of calculus on $(x_1, x_2)$.
* `Papers.arxiv_2412_20934.IsStationaryDensityOn`,
  `Papers.arxiv_2412_20934.stationaryMeasure`,
  `Papers.arxiv_2412_20934.isStationaryDensityOn_of_withDensity`: stationary probability
  densities on $(x_1, x_2)$ and `withDensity` measure bridge.
* `Papers.arxiv_2412_20934.firstMoment`, `Papers.arxiv_2412_20934.secondMoment`,
  `Papers.arxiv_2412_20934.stationaryVariance`, `Papers.arxiv_2412_20934.cdfOn`,
  `Papers.arxiv_2412_20934.firstMoment_mem_openInterval`,
  `Papers.arxiv_2412_20934.stationaryVariance_pos`: moments, variance positivity, and cumulative
  distribution calculus.

## Source correspondence

Corresponds to `Diffusion_Process_ArXiv_Format.tex`
(`arXiv:2412.20934v1`):
* Section 2.1:
  `openInterval`, `rightFilter`, `leftFilter`, `IsStationaryDensityOn`, and `stationaryMeasure`.
* Section 4 & Appendix A:
  `firstMoment`, `secondMoment`, `stationaryVariance`, `firstMoment_mem_openInterval`, and
  `stationaryVariance_pos`.
* Section 5: `cdfOn`, `hasDerivAt_cdfOn`, `tendsto_cdfOn_rightFilter`, and
  `tendsto_cdfOn_leftFilter`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal Interval

namespace Papers.arxiv_2412_20934

section OpenIntervalsAndFilters

/-- Open real interval $(x_1, x_2) \subseteq \mathbb{R}$ associated with extended real endpoints
$-\infty \le x_1 < x_2 \le \infty$. -/
def openInterval (x₁ x₂ : EReal) : Set ℝ :=
  {x : ℝ | x₁ < (x : EReal) ∧ (x : EReal) < x₂}

/-- Definitional set equality for `openInterval`. -/
lemma openInterval_def (x₁ x₂ : EReal) :
    openInterval x₁ x₂ = {x : ℝ | x₁ < (x : EReal) ∧ (x : EReal) < x₂} := rfl

/-- Membership characterization for `openInterval`. -/
@[simp, grind =] lemma mem_openInterval {x₁ x₂ : EReal} {x : ℝ} :
    x ∈ openInterval x₁ x₂ ↔ x₁ < (x : EReal) ∧ (x : EReal) < x₂ := Iff.rfl

/-- An open interval with two finite endpoints coincides with `Set.Ioo`. -/
@[simp] theorem openInterval_coe_coe (a b : ℝ) :
    openInterval (a : EReal) (b : EReal) = Set.Ioo a b := by
  ext x; simp only [mem_openInterval, EReal.coe_lt_coe_iff, Set.mem_Ioo]

/-- An open interval with finite left endpoint and `⊤` right endpoint coincides with `Set.Ioi`. -/
@[simp] theorem openInterval_coe_top (a : ℝ) :
    openInterval (a : EReal) ⊤ = Set.Ioi a := by
  ext x; simp only [mem_openInterval, EReal.coe_lt_coe_iff, EReal.coe_lt_top, and_true, Set.mem_Ioi]

/-- An open interval with `⊥` left endpoint and finite right endpoint coincides with `Set.Iio`. -/
@[simp] theorem openInterval_bot_coe (b : ℝ) :
    openInterval ⊥ (b : EReal) = Set.Iio b := by
  ext x; simp only [mem_openInterval, EReal.bot_lt_coe, EReal.coe_lt_coe_iff, true_and, Set.mem_Iio]

/-- The open interval `(⊥, ⊤)` is all of `ℝ`. -/
@[simp] theorem openInterval_bot_top : openInterval ⊥ ⊤ = Set.univ := by
  ext x; simp only [mem_openInterval, EReal.bot_lt_coe, EReal.coe_lt_top, and_self, Set.mem_univ]

/-- Every `openInterval x₁ x₂` is open in `ℝ`. -/
theorem isOpen_openInterval (x₁ x₂ : EReal) : IsOpen (openInterval x₁ x₂) :=
  isOpen_Ioo.preimage continuous_coe_real_ereal

/-- Every `openInterval x₁ x₂` is Borel measurable in `ℝ`. -/
theorem measurableSet_openInterval (x₁ x₂ : EReal) : MeasurableSet (openInterval x₁ x₂) :=
  (isOpen_openInterval x₁ x₂).measurableSet

/-- Convexity of `openInterval x₁ x₂` in `ℝ`. -/
theorem convex_openInterval (x₁ x₂ : EReal) : Convex ℝ (openInterval x₁ x₂) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_openInterval, smul_eq_mul] at hx hy ⊢
  have h1 : a * min x y + b * min x y ≤ a * x + b * y :=
    add_le_add (mul_le_mul_of_nonneg_left (min_le_left x y) ha)
      (mul_le_mul_of_nonneg_left (min_le_right x y) hb)
  have h2 : a * x + b * y ≤ a * max x y + b * max x y :=
    add_le_add (mul_le_mul_of_nonneg_left (le_max_left x y) ha)
      (mul_le_mul_of_nonneg_left (le_max_right x y) hb)
  have hmin : min x y ≤ a * x + b * y := by
    calc min x y = (a + b) * min x y := by rw [hab, one_mul]
      _ = a * min x y + b * min x y := by ring
      _ ≤ a * x + b * y := h1
  have hmax : a * x + b * y ≤ max x y := by
    calc a * x + b * y ≤ a * max x y + b * max x y := h2
      _ = (a + b) * max x y := by ring
      _ = max x y := by rw [hab, one_mul]
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy] at hmin; rw [max_eq_right hxy] at hmax
    exact ⟨lt_of_lt_of_le hx.1 (EReal.coe_le_coe hmin),
      lt_of_le_of_lt (EReal.coe_le_coe hmax) hy.2⟩
  · rw [min_eq_right hyx] at hmin; rw [max_eq_left hyx] at hmax
    exact ⟨lt_of_lt_of_le hy.1 (EReal.coe_le_coe hmin),
      lt_of_le_of_lt (EReal.coe_le_coe hmax) hx.2⟩

/-- Whenever `x₁ < x₂` in `EReal`, `openInterval x₁ x₂` is nonempty. -/
theorem nonempty_openInterval {x₁ x₂ : EReal} (hx : x₁ < x₂) : (openInterval x₁ x₂).Nonempty := by
  obtain ⟨y, hy₁, hy₂⟩ := exists_between hx
  lift y to ℝ using ⟨ne_of_lt (lt_of_lt_of_le hy₂ le_top), ne_of_gt (lt_of_le_of_lt bot_le hy₁)⟩
  exact ⟨y, hy₁, hy₂⟩

/-- Whenever `x₁ < x₂` in `EReal`, `openInterval x₁ x₂` has strictly positive Lebesgue measure. -/
theorem volume_openInterval_pos {x₁ x₂ : EReal} (hx : x₁ < x₂) :
    0 < volume (openInterval x₁ x₂) :=
  (isOpen_openInterval x₁ x₂).measure_pos volume (nonempty_openInterval hx)

/-- Filter on `ℝ` representing approach to the left endpoint $x_1$ from inside $(x_1, x_2)$. -/
noncomputable def rightFilter (x₁ : EReal) : Filter ℝ :=
  Filter.comap ((↑) : ℝ → EReal) (nhdsWithin x₁ (Set.Ioi x₁))

/-- Definitional filter equality for `rightFilter`. -/
lemma rightFilter_def (x₁ : EReal) :
    rightFilter x₁ = Filter.comap ((↑) : ℝ → EReal) (nhdsWithin x₁ (Set.Ioi x₁)) := rfl

/-- Filter on `ℝ` representing approach to the right endpoint $x_2$ from inside $(x_1, x_2)$. -/
noncomputable def leftFilter (x₂ : EReal) : Filter ℝ :=
  Filter.comap ((↑) : ℝ → EReal) (nhdsWithin x₂ (Set.Iio x₂))

/-- Definitional filter equality for `leftFilter`. -/
lemma leftFilter_def (x₂ : EReal) :
    leftFilter x₂ = Filter.comap ((↑) : ℝ → EReal) (nhdsWithin x₂ (Set.Iio x₂)) := rfl

/-- At a finite left endpoint `a : ℝ`, `rightFilter (a : EReal)` is `nhdsWithin a (Set.Ioi a)`. -/
@[simp] theorem rightFilter_coe (a : ℝ) :
    rightFilter (a : EReal) = nhdsWithin a (Set.Ioi a) := by
  rw [rightFilter_def, nhdsWithin, Filter.comap_inf, Filter.comap_principal,
    ← EReal.isOpenEmbedding_coe.isInducing.nhds_eq_comap]
  have hpre : ((↑) : ℝ → EReal) ⁻¹' Set.Ioi (a : EReal) = Set.Ioi a := by ext x; simp
  rw [hpre, nhdsWithin]

/-- At `⊥`, `rightFilter ⊥` is `Filter.atBot` ($x \to -\infty$). -/
@[simp] theorem rightFilter_bot : rightFilter ⊥ = Filter.atBot := by
  rw [rightFilter_def, nhdsWithin, Filter.comap_inf, Filter.comap_principal]
  have hpre : ((↑) : ℝ → EReal) ⁻¹' Set.Ioi (⊥ : EReal) = Set.univ := by ext x; simp
  rw [hpre, Filter.principal_univ, inf_top_eq]
  ext s; rw [Filter.mem_comap, Filter.mem_atBot_sets]
  constructor
  · rintro ⟨t, ht, hts⟩
    obtain ⟨b, hb⟩ := EReal.mem_nhds_bot_iff.mp ht
    exact ⟨b - 1, fun x hx ↦ hts (hb (EReal.coe_lt_coe (lt_of_le_of_lt hx (sub_one_lt b))))⟩
  · rintro ⟨b, hb⟩
    refine ⟨Set.Iio (b : EReal), Iio_mem_nhds (EReal.bot_lt_coe b), ?_⟩
    exact fun x hx ↦ hb x (EReal.coe_lt_coe_iff.mp (Set.mem_preimage.mp hx)).le

/-- At a finite right endpoint `b : ℝ`, `leftFilter (b : EReal)` is `nhdsWithin b (Set.Iio b)`. -/
@[simp] theorem leftFilter_coe (b : ℝ) :
    leftFilter (b : EReal) = nhdsWithin b (Set.Iio b) := by
  rw [leftFilter_def, nhdsWithin, Filter.comap_inf, Filter.comap_principal,
    ← EReal.isOpenEmbedding_coe.isInducing.nhds_eq_comap]
  have hpre : ((↑) : ℝ → EReal) ⁻¹' Set.Iio (b : EReal) = Set.Iio b := by ext x; simp
  rw [hpre, nhdsWithin]

/-- At `⊤`, `leftFilter ⊤` is `Filter.atTop` ($x \to +\infty$). -/
@[simp] theorem leftFilter_top : leftFilter ⊤ = Filter.atTop := by
  rw [leftFilter_def, nhdsWithin, Filter.comap_inf, Filter.comap_principal]
  have hpre : ((↑) : ℝ → EReal) ⁻¹' Set.Iio (⊤ : EReal) = Set.univ := by ext x; simp
  rw [hpre, Filter.principal_univ, inf_top_eq]
  ext s; rw [Filter.mem_comap, Filter.mem_atTop_sets]
  constructor
  · rintro ⟨t, ht, hts⟩
    obtain ⟨a, ha⟩ := EReal.mem_nhds_top_iff.mp ht
    exact ⟨a + 1, fun x hx ↦ hts (ha (EReal.coe_lt_coe (lt_of_lt_of_le (lt_add_one a) hx)))⟩
  · rintro ⟨a, ha⟩
    refine ⟨Set.Ioi (a : EReal), Ioi_mem_nhds (EReal.coe_lt_top a), ?_⟩
    exact fun x hx ↦ ha x (EReal.coe_lt_coe_iff.mp (Set.mem_preimage.mp hx)).le

/-- For `x₁ < x₂`, the open interval `openInterval x₁ x₂` belongs to `rightFilter x₁`. -/
theorem openInterval_mem_rightFilter {x₁ x₂ : EReal} (hx : x₁ < x₂) :
    openInterval x₁ x₂ ∈ rightFilter x₁ := by
  rw [rightFilter_def, Filter.mem_comap]
  refine ⟨Set.Ioo x₁ x₂, ?_, fun x hx' ↦ hx'⟩
  rw [nhdsWithin, Filter.mem_inf_principal]
  filter_upwards [Iio_mem_nhds hx] with y hy₁ hy₂
  exact ⟨hy₂, hy₁⟩

/-- For `x₁ < x₂`, the open interval `openInterval x₁ x₂` belongs to `leftFilter x₂`. -/
theorem openInterval_mem_leftFilter {x₁ x₂ : EReal} (hx : x₁ < x₂) :
    openInterval x₁ x₂ ∈ leftFilter x₂ := by
  rw [leftFilter_def, Filter.mem_comap]
  refine ⟨Set.Ioo x₁ x₂, ?_, fun x hx' ↦ hx'⟩
  rw [nhdsWithin, Filter.mem_inf_principal]
  filter_upwards [Ioi_mem_nhds hx] with y hy₁ hy₂
  exact ⟨hy₁, hy₂⟩

private lemma rightFilter_isCountablyGenerated (x₁ : EReal) :
    (rightFilter x₁).IsCountablyGenerated := by
  induction x₁ using EReal.rec with
  | bot => rw [rightFilter_bot]; infer_instance
  | coe a => rw [rightFilter_coe]; infer_instance
  | top =>
    have htop : rightFilter ⊤ = ⊥ := by
      rw [rightFilter_def, Set.Ioi_top, nhdsWithin_empty, Filter.comap_bot]
    rw [htop]; infer_instance

private lemma leftFilter_isCountablyGenerated (x₂ : EReal) :
    (leftFilter x₂).IsCountablyGenerated := by
  induction x₂ using EReal.rec with
  | bot =>
    have hbot : leftFilter ⊥ = ⊥ := by
      rw [leftFilter_def, Set.Iio_bot, nhdsWithin_empty, Filter.comap_bot]
    rw [hbot]; infer_instance
  | coe b => rw [leftFilter_coe]; infer_instance
  | top => rw [leftFilter_top]; infer_instance

/-- Any function continuous on an open subset `U ⊆ ℝ` and vanishing outside `U` is Borel
measurable on `ℝ`. -/
theorem measurable_of_continuousOn_open_of_eq_zero_off {U : Set ℝ} (hU : IsOpen U)
    {f : ℝ → ℝ} (hf : ContinuousOn f U) (hoff : ∀ x ∉ U, f x = 0) : Measurable f := by
  classical
  have hind : U.indicator f = f := by ext x; by_cases hx : x ∈ U <;> simp [hx, hoff]
  rw [← hind]
  refine measurable_of_isOpen fun V hV ↦ ?_
  have hpre : U.indicator f ⁻¹' V = (U ∩ f ⁻¹' V) ∪ (if (0 : ℝ) ∈ V then Uᶜ else ∅) := by
    ext x; by_cases hx : x ∈ U <;> by_cases h0 : (0 : ℝ) ∈ V <;> simp [hx, h0]
  rw [hpre]
  refine MeasurableSet.union (hf.isOpen_inter_preimage hU hV).measurableSet ?_
  split_ifs
  · exact hU.isClosed_compl.measurableSet
  · exact MeasurableSet.empty

private lemma integrable_of_integrableOn_of_eq_zero_off {U : Set ℝ} (hU : MeasurableSet U)
    {f : ℝ → ℝ} (hint : IntegrableOn f U) (hoff : ∀ x ∉ U, f x = 0) : Integrable f := by
  have hind : U.indicator f = f := by ext x; by_cases hx : x ∈ U <;> simp [hx, hoff]
  rw [← hind, integrable_indicator_iff hU]
  exact hint

private lemma openInterval_sub_openInterval {x₁ x₂ : EReal} {c : ℝ}
    (hc : c ∈ openInterval x₁ x₂) :
    openInterval x₁ (c : EReal) ⊆ openInterval x₁ x₂ :=
  fun _ hz ↦ ⟨hz.1, hz.2.trans hc.2⟩

private lemma openInterval_union_Ioo_eq_diff {x₁ : EReal} {c x : ℝ}
    (hc : x₁ < (c : EReal)) (hcx : c ≤ x) :
    openInterval x₁ (c : EReal) ∪ Set.Ioo c x = openInterval x₁ (x : EReal) \ {c} := by
  ext z
  simp only [Set.mem_union, mem_openInterval, Set.mem_Ioo, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨hz₁, hz₂⟩ | ⟨hz₁, hz₂⟩)
    · have hzc : z < c := EReal.coe_lt_coe_iff.mp hz₂
      exact ⟨⟨hz₁, EReal.coe_lt_coe (hzc.trans_le hcx)⟩, hzc.ne⟩
    · exact ⟨⟨hc.trans (EReal.coe_lt_coe hz₁), EReal.coe_lt_coe hz₂⟩, hz₁.ne'⟩
  · rintro ⟨⟨hz₁, hz₂⟩, hzc⟩
    rcases lt_or_gt_of_ne hzc with hlt | hgt
    · exact Or.inl ⟨hz₁, EReal.coe_lt_coe hlt⟩
    · exact Or.inr ⟨hgt, EReal.coe_lt_coe_iff.mp hz₂⟩

private lemma setIntegral_openInterval_eq_add_intervalIntegral {x₁ x₂ : EReal} {g : ℝ → ℝ}
    (hg : IntegrableOn g (openInterval x₁ x₂)) {c x : ℝ}
    (hc : c ∈ openInterval x₁ x₂) (hx : x ∈ openInterval x₁ x₂) :
    ∫ z in openInterval x₁ (x : EReal), g z =
      (∫ z in openInterval x₁ (c : EReal), g z) + ∫ z in c..x, g z := by
  have hle_case : ∀ {u v : ℝ}, u ∈ openInterval x₁ x₂ → v ∈ openInterval x₁ x₂ → u ≤ v →
      ∫ z in openInterval x₁ (v : EReal), g z =
        (∫ z in openInterval x₁ (u : EReal), g z) + ∫ z in u..v, g z := by
    intro u v hu hv huv
    let S := openInterval x₁ (v : EReal)
    have hdisj : Disjoint (openInterval x₁ (u : EReal)) (Set.Ioo u v) := by
      rw [Set.disjoint_left]
      exact fun z hz₁ hz₂ ↦ not_lt_of_ge hz₂.1.le (EReal.coe_lt_coe_iff.mp hz₁.2)
    have hint_u : IntegrableOn g (openInterval x₁ (u : EReal)) :=
      hg.mono_set (openInterval_sub_openInterval hu)
    have hint_Ioo : IntegrableOn g (Set.Ioo u v) := hg.mono_set fun z (hz : z ∈ Set.Ioo u v) ↦
      ⟨hu.1.trans (EReal.coe_lt_coe hz.1), (EReal.coe_lt_coe hz.2).trans hv.2⟩
    have hint_v : IntegrableOn g S := hg.mono_set (openInterval_sub_openInterval hv)
    have hzero : ∫ z in S ∩ {u}, g z = 0 := by
      rw [Measure.restrict_eq_zero.mpr (measure_mono_null Set.inter_subset_right
        (measure_singleton u)), integral_zero_measure]
    have hsplit : ∫ z in S, g z = ∫ z in S \ {u}, g z := by
      conv_lhs => rw [← Set.sdiff_union_inter S {u}]
      rw [setIntegral_union Set.disjoint_sdiff_inter
        ((measurableSet_openInterval x₁ (v : EReal)).inter (measurableSet_singleton u))
        (hint_v.mono_set Set.sdiff_subset) (hint_v.mono_set Set.inter_subset_left), hzero, add_zero]
    rw [hsplit, ← openInterval_union_Ioo_eq_diff hu.1 huv,
      setIntegral_union hdisj measurableSet_Ioo hint_u hint_Ioo,
      intervalIntegral.integral_of_le huv, integral_Ioc_eq_integral_Ioo]
  rcases le_total c x with hcx | hxc
  · exact hle_case hc hx hcx
  · rw [hle_case hx hc hxc, intervalIntegral.integral_symm]; ring

/-- Cumulative integral calculus on `(x₁, x₂)`: if `g` is continuous and integrable on
`openInterval x₁ x₂`, then $y \mapsto \int_{x_1}^y g(z)\,\mathrm{d}z$ is differentiable at
every $x \in (x_1, x_2)$ with derivative $g(x)$. -/
theorem hasDerivAt_setIntegral_openInterval {x₁ x₂ : EReal} {g : ℝ → ℝ} {x : ℝ}
    (hg_cont : ContinuousOn g (openInterval x₁ x₂))
    (hg_int : IntegrableOn g (openInterval x₁ x₂))
    (hx : x ∈ openInterval x₁ x₂) :
    HasDerivAt (fun (y : ℝ) ↦ ∫ z in openInterval x₁ (y : EReal), g z) (g x) x := by
  have hopen : openInterval x₁ x₂ ∈ 𝓝 (x : ℝ) := (isOpen_openInterval x₁ x₂).mem_nhds hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hopen
  have hIcc : Set.Icc (x - ε / 2) x ⊆ openInterval x₁ x₂ := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  have hc_mem : x - ε / 2 ∈ openInterval x₁ x₂ := hIcc ⟨le_rfl, by linarith⟩
  have hint_ball : IntervalIntegrable g volume (x - ε / 2) x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact hg_int.mono_set (Set.Ioc_subset_Icc_self.trans hIcc)
  have hmeas : Measurable ((openInterval x₁ x₂).indicator g) :=
    measurable_of_continuousOn_open_of_eq_zero_off (isOpen_openInterval x₁ x₂)
      (hg_cont.congr fun y hy ↦ Set.indicator_of_mem hy g)
      fun y hy ↦ Set.indicator_of_notMem hy g
  have hsm : StronglyMeasurableAtFilter g (𝓝 x) :=
    ⟨openInterval x₁ x₂, hopen, hmeas.aestronglyMeasurable.restrict.congr
      (ae_restrict_of_forall_mem (measurableSet_openInterval x₁ x₂) fun y hy ↦
        Set.indicator_of_mem hy g)⟩
  have hderiv_int : HasDerivAt (fun (y : ℝ) ↦ ∫ z in (x - ε / 2)..y, g z) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right hint_ball hsm (hg_cont.continuousAt hopen)
  have heq : (fun (y : ℝ) ↦ ∫ z in openInterval x₁ (y : EReal), g z) =ᶠ[𝓝 x]
      fun (y : ℝ) ↦ (∫ z in openInterval x₁ ((x - ε / 2 : ℝ) : EReal), g z) +
        ∫ z in (x - ε / 2)..y, g z := by
    filter_upwards [hopen] with y hy
    exact setIntegral_openInterval_eq_add_intervalIntegral hg_int hc_mem hy
  exact (hderiv_int.const_add _).congr_of_eventuallyEq heq

/-- Left-endpoint limit of the cumulative integral on `(x₁, x₂)`: for any `g` integrable on
`openInterval x₁ x₂`, $\int_{x_1}^x g(z)\,\mathrm{d}z \to 0$ along `rightFilter x₁`. -/
theorem tendsto_setIntegral_openInterval_rightFilter {x₁ x₂ : EReal} {g : ℝ → ℝ}
    (hx : x₁ < x₂) (hg_int : IntegrableOn g (openInterval x₁ x₂)) :
    Tendsto (fun (x : ℝ) ↦ ∫ z in openInterval x₁ (x : EReal), g z) (rightFilter x₁) (nhds 0) := by
  have : (rightFilter x₁).IsCountablyGenerated := rightFilter_isCountablyGenerated x₁
  have hdom : Tendsto (fun (x : ℝ) ↦ ∫ z in openInterval x₁ x₂,
      (openInterval x₁ (x : EReal)).indicator g z) (rightFilter x₁)
      (nhds (∫ _ in openInterval x₁ x₂, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖g z‖) ?_ ?_ hg_int.norm ?_
    · exact Eventually.of_forall fun (x : ℝ) ↦
        hg_int.aestronglyMeasurable.indicator (measurableSet_openInterval x₁ (x : EReal))
    · exact Eventually.of_forall fun (x : ℝ) ↦ ae_of_all _ fun z ↦ norm_indicator_le_norm_self g z
    · rw [ae_restrict_iff' (measurableSet_openInterval x₁ x₂)]
      refine ae_of_all _ fun z hz ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [openInterval_mem_rightFilter hz.1] with x hx'
      have hnot : z ∉ openInterval x₁ (x : EReal) := fun hmem ↦
        not_lt_of_ge (EReal.coe_lt_coe_iff.mp hmem.2).le (EReal.coe_lt_coe_iff.mp hx'.2)
      simp [Set.indicator_of_notMem hnot]
  rw [integral_zero] at hdom
  refine hdom.congr' ?_
  filter_upwards [openInterval_mem_rightFilter hx] with x hx'
  rw [setIntegral_indicator (measurableSet_openInterval x₁ (x : EReal)),
    Set.inter_eq_self_of_subset_right (openInterval_sub_openInterval hx')]

/-- Right-endpoint limit of the cumulative integral on `(x₁, x₂)`: for any `g` integrable on
`openInterval x₁ x₂`, $\int_{x_1}^x g(z)\,\mathrm{d}z \to \int_{x_1}^{x_2} g(z)\,\mathrm{d}z$
along `leftFilter x₂`. -/
theorem tendsto_setIntegral_openInterval_leftFilter {x₁ x₂ : EReal} {g : ℝ → ℝ}
    (hx : x₁ < x₂) (hg_int : IntegrableOn g (openInterval x₁ x₂)) :
    Tendsto (fun (x : ℝ) ↦ ∫ z in openInterval x₁ (x : EReal), g z) (leftFilter x₂)
      (nhds (∫ z in openInterval x₁ x₂, g z)) := by
  have : (leftFilter x₂).IsCountablyGenerated := leftFilter_isCountablyGenerated x₂
  have hdom : Tendsto (fun (x : ℝ) ↦ ∫ z in openInterval x₁ x₂,
      (openInterval x₁ (x : EReal)).indicator g z) (leftFilter x₂)
      (nhds (∫ z in openInterval x₁ x₂, g z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖g z‖) ?_ ?_ hg_int.norm ?_
    · exact Eventually.of_forall fun (x : ℝ) ↦
        hg_int.aestronglyMeasurable.indicator (measurableSet_openInterval x₁ (x : EReal))
    · exact Eventually.of_forall fun (x : ℝ) ↦ ae_of_all _ fun z ↦ norm_indicator_le_norm_self g z
    · rw [ae_restrict_iff' (measurableSet_openInterval x₁ x₂)]
      refine ae_of_all _ fun z hz ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [openInterval_mem_leftFilter hz.2] with x hx'
      have hmem : z ∈ openInterval x₁ (x : EReal) := ⟨hz.1, hx'.1⟩
      simp [Set.indicator_of_mem hmem]
  refine hdom.congr' ?_
  filter_upwards [openInterval_mem_leftFilter hx] with x hx'
  rw [setIntegral_indicator (measurableSet_openInterval x₁ (x : EReal)),
    Set.inter_eq_self_of_subset_right (openInterval_sub_openInterval hx')]

/-- Fundamental theorem of calculus on `openInterval x₁ x₂`: if `F` has derivative `F'` on
`openInterval x₁ x₂`, `F'` is integrable on `openInterval x₁ x₂`, and `F` tends to `l₁` along
`rightFilter x₁` and to `l₂` along `leftFilter x₂`, then
$\int_{x_1}^{x_2} F'(x)\,\mathrm{d}x = l_2 - l_1$. -/
theorem integral_openInterval_of_hasDerivAt_of_tendsto {x₁ x₂ : EReal} (hx : x₁ < x₂)
    {F F' : ℝ → ℝ} {l₁ l₂ : ℝ}
    (hderiv : ∀ x ∈ openInterval x₁ x₂, HasDerivAt F (F' x) x)
    (hint : IntegrableOn F' (openInterval x₁ x₂))
    (ht₁ : Tendsto F (rightFilter x₁) (nhds l₁))
    (ht₂ : Tendsto F (leftFilter x₂) (nhds l₂)) :
    ∫ x in openInterval x₁ x₂, F' x = l₂ - l₁ := by
  obtain ⟨c, hc⟩ := nonempty_openInterval hx
  have hrel : ∀ x ∈ openInterval x₁ x₂,
      ∫ z in openInterval x₁ (x : EReal), F' z =
        (∫ z in openInterval x₁ (c : EReal), F' z) + (F x - F c) := by
    intro x hx'
    rw [setIntegral_openInterval_eq_add_intervalIntegral hint hc hx']
    congr 1
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
    · intro y hy
      apply hderiv y
      rw [Set.mem_uIcc] at hy
      rcases hy with ⟨hcy, hyx⟩ | ⟨hxy, hyc⟩
      · exact ⟨hc.1.trans_le (EReal.coe_le_coe hcy), (EReal.coe_le_coe hyx).trans_lt hx'.2⟩
      · exact ⟨hx'.1.trans_le (EReal.coe_le_coe hxy), (EReal.coe_le_coe hyc).trans_lt hc.2⟩
    · rcases le_total c x with hcx | hxc
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcx]
        exact hint.mono_set fun y hy ↦
          ⟨hc.1.trans (EReal.coe_lt_coe hy.1), (EReal.coe_le_coe hy.2).trans_lt hx'.2⟩
      · refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hxc).mpr ?_ |>.symm
        exact hint.mono_set fun y hy ↦
          ⟨hx'.1.trans (EReal.coe_lt_coe hy.1), (EReal.coe_le_coe hy.2).trans_lt hc.2⟩
  have hlim₁ : Tendsto (fun (x : ℝ) ↦ ∫ z in openInterval x₁ (x : EReal), F' z)
      (rightFilter x₁) (nhds ((∫ z in openInterval x₁ (c : EReal), F' z) + (l₁ - F c))) := by
    refine ((ht₁.sub_const (F c)).const_add _).congr' ?_
    filter_upwards [openInterval_mem_rightFilter hx] with x hx'
    exact (hrel x hx').symm
  have hlim₂ : Tendsto (fun (x : ℝ) ↦ ∫ z in openInterval x₁ (x : EReal), F' z)
      (leftFilter x₂) (nhds ((∫ z in openInterval x₁ (c : EReal), F' z) + (l₂ - F c))) := by
    refine ((ht₂.sub_const (F c)).const_add _).congr' ?_
    filter_upwards [openInterval_mem_leftFilter hx] with x hx'
    exact (hrel x hx').symm
  have : (rightFilter x₁).NeBot := by
    induction x₁ using EReal.rec with
    | bot => rw [rightFilter_bot]; infer_instance
    | coe a => rw [rightFilter_coe]; exact nhdsGT_neBot a
    | top => exact False.elim (not_top_lt hx)
  have : (leftFilter x₂).NeBot := by
    induction x₂ using EReal.rec with
    | bot => exact False.elim (not_lt_bot hx)
    | coe b => rw [leftFilter_coe]; exact nhdsLT_neBot b
    | top => rw [leftFilter_top]; infer_instance
  have hc_val : 0 = (∫ z in openInterval x₁ (c : EReal), F' z) + (l₁ - F c) :=
    tendsto_nhds_unique (tendsto_setIntegral_openInterval_rightFilter hx hint) hlim₁
  have htot : ∫ z in openInterval x₁ x₂, F' z =
      (∫ z in openInterval x₁ (c : EReal), F' z) + (l₂ - F c) :=
    tendsto_nhds_unique (tendsto_setIntegral_openInterval_leftFilter hx hint) hlim₂
  linarith

end OpenIntervalsAndFilters

section StationaryDensitiesAndMoments

/-- Stationary probability density $\pi : \mathbb{R} \to \mathbb{R}$ supported on $(x_1, x_2)$
with finite second moment. -/
structure IsStationaryDensityOn (x₁ x₂ : EReal) (π : ℝ → ℝ) : Prop where
  /-- The left endpoint is strictly less than the right endpoint. -/
  lt : x₁ < x₂
  /-- The density is continuous on the open interval $(x_1, x_2)$. -/
  continuousOn_pi : ContinuousOn π (openInterval x₁ x₂)
  /-- The density is strictly positive on $(x_1, x_2)$. -/
  pos_on : ∀ x ∈ openInterval x₁ x₂, 0 < π x
  /-- The density vanishes outside $(x_1, x_2)$. -/
  eq_zero_off : ∀ x ∉ openInterval x₁ x₂, π x = 0
  /-- The density is Lebesgue integrable on $(x_1, x_2)$. -/
  integrableOn_pi : IntegrableOn π (openInterval x₁ x₂)
  /-- The density has total mass $1$ on $(x_1, x_2)$. -/
  integral_eq_one : ∫ x in openInterval x₁ x₂, π x = 1
  /-- The second moment integrand $x^2 \pi(x)$ is integrable on $(x_1, x_2)$. -/
  integrableOn_sq_mul_pi : IntegrableOn (fun x ↦ x ^ 2 * π x) (openInterval x₁ x₂)

/-- Logical equivalence unfolding `IsStationaryDensityOn`. -/
lemma isStationaryDensityOn_iff (x₁ x₂ : EReal) (π : ℝ → ℝ) :
    IsStationaryDensityOn x₁ x₂ π ↔
      x₁ < x₂ ∧ ContinuousOn π (openInterval x₁ x₂) ∧
        (∀ x ∈ openInterval x₁ x₂, 0 < π x) ∧ (∀ x ∉ openInterval x₁ x₂, π x = 0) ∧
        IntegrableOn π (openInterval x₁ x₂) ∧ (∫ x in openInterval x₁ x₂, π x = 1) ∧
        IntegrableOn (fun x ↦ x ^ 2 * π x) (openInterval x₁ x₂) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Global nonnegativity of a stationary density on `ℝ`. -/
theorem IsStationaryDensityOn.nonneg {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) (x : ℝ) : 0 ≤ π x := by
  by_cases hx : x ∈ openInterval x₁ x₂
  · exact (hπ.pos_on x hx).le
  · rw [hπ.eq_zero_off x hx]

/-- Global Lebesgue integrability of a stationary density on `ℝ`. -/
theorem IsStationaryDensityOn.integrable {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) : Integrable π :=
  integrable_of_integrableOn_of_eq_zero_off (measurableSet_openInterval x₁ x₂)
    hπ.integrableOn_pi hπ.eq_zero_off

/-- Global Lebesgue integrability of $x \mapsto x^2 \pi(x)$ on `ℝ`. -/
theorem IsStationaryDensityOn.integrable_sq_mul {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) : Integrable (fun x ↦ x ^ 2 * π x) :=
  integrable_of_integrableOn_of_eq_zero_off (measurableSet_openInterval x₁ x₂)
    hπ.integrableOn_sq_mul_pi fun x hx ↦ by rw [hπ.eq_zero_off x hx, mul_zero]

/-- Stationary probability measure $\mu(\mathrm{d}x) = \mathbf{1}_{(x_1, x_2)}(x)\,\pi(x)\,
\mathrm{d}x$ associated with a density $\pi$ on $(x_1, x_2)$. -/
noncomputable def stationaryMeasure (x₁ x₂ : EReal) (π : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (openInterval x₁ x₂)).withDensity (fun x ↦ ENNReal.ofReal (π x))

/-- Definitional measure equality for `stationaryMeasure`. -/
lemma stationaryMeasure_def (x₁ x₂ : EReal) (π : ℝ → ℝ) :
    stationaryMeasure x₁ x₂ π =
      (volume.restrict (openInterval x₁ x₂)).withDensity (fun x ↦ ENNReal.ofReal (π x)) := rfl

/-- For a stationary density vanishing outside `(x₁, x₂)`, `stationaryMeasure x₁ x₂ π` coincides
with `volume.withDensity (fun x ↦ ENNReal.ofReal (π x))`. -/
theorem stationaryMeasure_eq_withDensity {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    stationaryMeasure x₁ x₂ π = volume.withDensity (fun x ↦ ENNReal.ofReal (π x)) := by
  ext s hs
  rw [stationaryMeasure_def, withDensity_apply _ hs, withDensity_apply _ hs,
    Measure.restrict_restrict hs]
  have hind : (openInterval x₁ x₂).indicator (fun x ↦ ENNReal.ofReal (π x)) =
      fun x ↦ ENNReal.ofReal (π x) := by
    ext x; by_cases hx : x ∈ openInterval x₁ x₂ <;> simp [hx, hπ.eq_zero_off]
  calc
    ∫⁻ x in s ∩ openInterval x₁ x₂, ENNReal.ofReal (π x)
        = ∫⁻ x in openInterval x₁ x₂, ENNReal.ofReal (π x) ∂(volume.restrict s) := by
          rw [Measure.restrict_restrict (measurableSet_openInterval x₁ x₂), Set.inter_comm]
    _ = ∫⁻ x, (openInterval x₁ x₂).indicator (fun y ↦ ENNReal.ofReal (π y)) x
          ∂(volume.restrict s) := by rw [lintegral_indicator (measurableSet_openInterval x₁ x₂)]
    _ = ∫⁻ x in s, ENNReal.ofReal (π x) := by rw [hind]

/-- Every `IsStationaryDensityOn` induces a probability measure `stationaryMeasure x₁ x₂ π`. -/
theorem isProbabilityMeasure_stationaryMeasure {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    IsProbabilityMeasure (stationaryMeasure x₁ x₂ π) where
  measure_univ := by
    rw [stationaryMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hπ.integrableOn_pi (ae_of_all _ hπ.nonneg),
      hπ.integral_eq_one, ENNReal.ofReal_one]

/-- Reusable bridge connecting any probability measure `μ` presented as
`volume.withDensity (fun x ↦ ENNReal.ofReal (π x))` with `MemLp id 2 μ` to
`IsStationaryDensityOn x₁ x₂ π` and `stationaryMeasure x₁ x₂ π = μ`. -/
theorem isStationaryDensityOn_of_withDensity {x₁ x₂ : EReal} (hx : x₁ < x₂)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {π : ℝ → ℝ}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (π x)))
    (hcont : ContinuousOn π (openInterval x₁ x₂))
    (hpos : ∀ x ∈ openInterval x₁ x₂, 0 < π x)
    (hoff : ∀ x ∉ openInterval x₁ x₂, π x = 0)
    (hmem : MemLp id 2 μ) :
    IsStationaryDensityOn x₁ x₂ π ∧ stationaryMeasure x₁ x₂ π = μ := by
  have hmeas : Measurable π :=
    measurable_of_continuousOn_open_of_eq_zero_off (isOpen_openInterval x₁ x₂) hcont hoff
  have hnonneg : ∀ x, 0 ≤ π x := fun x ↦ by
    by_cases hx' : x ∈ openInterval x₁ x₂
    · exact (hpos x hx').le
    · rw [hoff x hx']
  have hint_glob : Integrable π :=
    TauCeti.Probability.integrable_of_eq_withDensity hμ hmeas.aemeasurable (ae_of_all _ hnonneg)
  have hint_one : ∫ x in openInterval x₁ x₂, π x = 1 := by
    have h1 : ∫ _ : ℝ, (1 : ℝ) ∂μ = 1 := by simp
    rw [hμ, TauCeti.Probability.integral_withDensity_ofReal hmeas.aemeasurable
      (ae_of_all _ hnonneg)] at h1
    have hind : (openInterval x₁ x₂).indicator π = π := by
      ext x; by_cases hx' : x ∈ openInterval x₁ x₂ <;> simp [hx', hoff]
    simpa [hind, ← integral_indicator (measurableSet_openInterval x₁ x₂)] using h1
  have hsq_mem : Integrable (fun x : ℝ ↦ x ^ 2) μ := by simpa using hmem.integrable_sq
  rw [hμ, TauCeti.Probability.integrable_withDensity_ofReal_iff hmeas.aemeasurable
    (ae_of_all _ hnonneg)] at hsq_mem
  have hint_sq : IntegrableOn (fun x ↦ x ^ 2 * π x) (openInterval x₁ x₂) :=
    (hsq_mem.congr (ae_of_all _ fun x ↦ mul_comm (π x) (x ^ 2))).integrableOn
  have hπ : IsStationaryDensityOn x₁ x₂ π :=
    ⟨hx, hcont, hpos, hoff, hint_glob.integrableOn, hint_one, hint_sq⟩
  exact ⟨hπ, (stationaryMeasure_eq_withDensity hπ).trans hμ.symm⟩

/-- First moment $m_1 = \int_{x_1}^{x_2} x \pi(x)\,\mathrm{d}x$ of $\pi$ on $(x_1, x_2)$. -/
noncomputable def firstMoment (x₁ x₂ : EReal) (π : ℝ → ℝ) : ℝ :=
  ∫ x in openInterval x₁ x₂, x * π x

/-- Definitional equation for `firstMoment`. -/
lemma firstMoment_def (x₁ x₂ : EReal) (π : ℝ → ℝ) :
    firstMoment x₁ x₂ π = ∫ x in openInterval x₁ x₂, x * π x := rfl

/-- Second moment $m_2 = \int_{x_1}^{x_2} x^2 \pi(x)\,\mathrm{d}x$ of $\pi$ on $(x_1, x_2)$. -/
noncomputable def secondMoment (x₁ x₂ : EReal) (π : ℝ → ℝ) : ℝ :=
  ∫ x in openInterval x₁ x₂, x ^ 2 * π x

/-- Definitional equation for `secondMoment`. -/
lemma secondMoment_def (x₁ x₂ : EReal) (π : ℝ → ℝ) :
    secondMoment x₁ x₂ π = ∫ x in openInterval x₁ x₂, x ^ 2 * π x := rfl

/-- Stationary variance $m_2 - m_1^2$ of $\pi$ on $(x_1, x_2)$. -/
noncomputable def stationaryVariance (x₁ x₂ : EReal) (π : ℝ → ℝ) : ℝ :=
  secondMoment x₁ x₂ π - firstMoment x₁ x₂ π ^ 2

/-- Definitional equation for `stationaryVariance`. -/
lemma stationaryVariance_def (x₁ x₂ : EReal) (π : ℝ → ℝ) :
    stationaryVariance x₁ x₂ π = secondMoment x₁ x₂ π - firstMoment x₁ x₂ π ^ 2 := rfl

/-- Cumulative distribution function $\Pi(x) = \int_{x_1}^x \pi(z)\,\mathrm{d}z$ of $\pi$
anchored at $x_1$. -/
noncomputable def cdfOn (x₁ : EReal) (π : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z in openInterval x₁ (x : EReal), π z

/-- Definitional function equality for `cdfOn`. -/
lemma cdfOn_def (x₁ : EReal) (π : ℝ → ℝ) :
    cdfOn x₁ π = fun (x : ℝ) ↦ ∫ z in openInterval x₁ (x : EReal), π z := rfl

/-- Pointwise evaluation of `cdfOn`. -/
@[simp, grind =] lemma cdfOn_apply (x₁ : EReal) (π : ℝ → ℝ) (x : ℝ) :
    cdfOn x₁ π x = ∫ z in openInterval x₁ (x : EReal), π z := rfl

/-- Integrability of $\pi \varphi$ from integrability of $\pi$ and $\pi \varphi^2$. -/
theorem integrableOn_mul_of_integrableOn_sq {U : Set ℝ} (hU : MeasurableSet U)
    {π φ : ℝ → ℝ} (hπ_nonneg : ∀ x ∈ U, 0 ≤ π x)
    (hπ_int : IntegrableOn π U) (hφ_sq : IntegrableOn (fun x ↦ π x * φ x ^ 2) U)
    (hφ_aem : AEStronglyMeasurable φ (volume.restrict U)) :
    IntegrableOn (fun x ↦ π x * φ x) U := by
  have haesm : AEStronglyMeasurable (fun x ↦ π x * φ x) (volume.restrict U) :=
    hπ_int.aestronglyMeasurable.mul hφ_aem
  refine (hπ_int.add hφ_sq).mono' haesm (ae_restrict_of_forall_mem hU fun x hx ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hπ_nonneg x hx)]
  have habs : |φ x| ≤ 1 + φ x ^ 2 := by
    rcases le_or_gt |φ x| 1 with h1 | h1
    · linarith [sq_nonneg (φ x)]
    · have hsq : |φ x| ≤ |φ x| ^ 2 := by nlinarith
      rw [sq_abs] at hsq; linarith
  calc π x * |φ x| ≤ π x * (1 + φ x ^ 2) := mul_le_mul_of_nonneg_left habs (hπ_nonneg x hx)
    _ = π x + π x * φ x ^ 2 := by ring

/-- Integrability of $x \mapsto x \pi(x)$ on `openInterval x₁ x₂` from finite zeroth and second
moments. -/
theorem integrableOn_id_mul_density {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    IntegrableOn (fun x ↦ x * π x) (openInterval x₁ x₂) := by
  have hsq : IntegrableOn (fun x ↦ π x * id x ^ 2) (openInterval x₁ x₂) :=
    hπ.integrableOn_sq_mul_pi.congr_fun (fun x _ ↦ by simp [mul_comm])
      (measurableSet_openInterval x₁ x₂)
  exact (integrableOn_mul_of_integrableOn_sq (measurableSet_openInterval x₁ x₂)
    (fun x hx ↦ (hπ.pos_on x hx).le) hπ.integrableOn_pi hsq
    measurable_id.aestronglyMeasurable).congr_fun
      (fun x _ ↦ mul_comm _ _) (measurableSet_openInterval x₁ x₂)

/-- Global integrability of $x \mapsto x \pi(x)$ on `ℝ`. -/
theorem integrable_id_mul_density {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    Integrable (fun x ↦ x * π x) :=
  integrable_of_integrableOn_of_eq_zero_off (measurableSet_openInterval x₁ x₂)
    (integrableOn_id_mul_density hπ) fun x hx ↦ by rw [hπ.eq_zero_off x hx, mul_zero]

/-- The identity random variable belongs to $L^2(\mathrm{stationaryMeasure}\ x_1\ x_2\ \pi)$. -/
theorem memLp_id_two_stationaryMeasure {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    MemLp id 2 (stationaryMeasure x₁ x₂ π) := by
  rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable,
    stationaryMeasure_eq_withDensity hπ,
    TauCeti.Probability.integrable_withDensity_ofReal_iff hπ.integrable.aemeasurable
      (ae_of_all _ hπ.nonneg)]
  exact hπ.integrable_sq_mul.congr (ae_of_all _ fun x ↦ by simp [mul_comm])

/-- `firstMoment x₁ x₂ π` equals $\int x\,\mathrm{d}\mu$ under `stationaryMeasure x₁ x₂ π`. -/
theorem firstMoment_eq_integral {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    firstMoment x₁ x₂ π = ∫ x, x ∂(stationaryMeasure x₁ x₂ π) := by
  rw [stationaryMeasure_eq_withDensity hπ,
    TauCeti.Probability.integral_withDensity_ofReal hπ.integrable.aemeasurable
      (ae_of_all _ hπ.nonneg), firstMoment_def]
  have hind : (openInterval x₁ x₂).indicator (fun x ↦ x * π x) = fun x ↦ x * π x := by
    ext x; by_cases hx : x ∈ openInterval x₁ x₂ <;> simp [hx, hπ.eq_zero_off]
  rw [← integral_indicator (measurableSet_openInterval x₁ x₂), hind]
  congr 1 with x; simp [mul_comm]

/-- `secondMoment x₁ x₂ π` equals $\int x^2\,\mathrm{d}\mu$ under `stationaryMeasure x₁ x₂ π`. -/
theorem secondMoment_eq_integral {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    secondMoment x₁ x₂ π = ∫ x, x ^ 2 ∂(stationaryMeasure x₁ x₂ π) := by
  rw [stationaryMeasure_eq_withDensity hπ,
    TauCeti.Probability.integral_withDensity_ofReal hπ.integrable.aemeasurable
      (ae_of_all _ hπ.nonneg), secondMoment_def]
  have hind : (openInterval x₁ x₂).indicator (fun x ↦ x ^ 2 * π x) = fun x ↦ x ^ 2 * π x := by
    ext x; by_cases hx : x ∈ openInterval x₁ x₂ <;> simp [hx, hπ.eq_zero_off]
  rw [← integral_indicator (measurableSet_openInterval x₁ x₂), hind]
  congr 1 with x; simp [mul_comm]

/-- `stationaryVariance x₁ x₂ π` agrees with Mathlib's `ProbabilityTheory.variance id` under
`stationaryMeasure x₁ x₂ π`. -/
theorem stationaryVariance_eq_variance {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    stationaryVariance x₁ x₂ π = variance id (stationaryMeasure x₁ x₂ π) := by
  have : IsProbabilityMeasure (stationaryMeasure x₁ x₂ π) :=
    isProbabilityMeasure_stationaryMeasure hπ
  rw [variance_eq_sub (memLp_id_two_stationaryMeasure hπ), stationaryVariance_def,
    secondMoment_eq_integral hπ, firstMoment_eq_integral hπ]
  rfl

/-- Centered integral representation of `stationaryVariance`:
$m_2 - m_1^2 = \int_{x_1}^{x_2} (x - m_1)^2 \pi(x)\,\mathrm{d}x$. -/
theorem stationaryVariance_eq_integral_sq_sub {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    stationaryVariance x₁ x₂ π =
      ∫ x in openInterval x₁ x₂, (x - firstMoment x₁ x₂ π) ^ 2 * π x := by
  set m₁ := firstMoment x₁ x₂ π
  have h0 := hπ.integrableOn_pi
  have h1 := integrableOn_id_mul_density hπ
  have h2 := hπ.integrableOn_sq_mul_pi
  have hfun : (fun x ↦ (x - m₁) ^ 2 * π x) =
      fun x ↦ (x ^ 2 * π x - (2 * m₁) * (x * π x)) + m₁ ^ 2 * π x := by ext x; ring
  have hs1 := h1.const_mul (2 * m₁)
  have hs0 := h0.const_mul (m₁ ^ 2)
  have hadd := integral_add (h2.sub hs1) hs0
  have hsub := integral_sub h2 hs1
  simp only [Pi.sub_apply, integral_const_mul] at hadd hsub
  rw [hfun, hadd, hsub, hπ.integral_eq_one, stationaryVariance_def, ← secondMoment_def,
    ← firstMoment_def]
  ring

private lemma setIntegral_pos_of_pos_on {x₁ x₂ : EReal} (hx : x₁ < x₂) {f : ℝ → ℝ}
    (hint : IntegrableOn f (openInterval x₁ x₂))
    (hpos : ∀ x ∈ openInterval x₁ x₂, 0 < f x) :
    0 < ∫ x in openInterval x₁ x₂, f x := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem (measurableSet_openInterval x₁ x₂) fun x hx' ↦ (hpos x hx').le)
    hint]
  exact lt_of_lt_of_le (volume_openInterval_pos hx)
    (measure_mono fun x hx' ↦ ⟨Function.mem_support.mpr (hpos x hx').ne', hx'⟩)

/-- The first moment $m_1$ lies strictly inside the open interval $(x_1, x_2)$. -/
theorem firstMoment_mem_openInterval {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    firstMoment x₁ x₂ π ∈ openInterval x₁ x₂ := by
  rw [mem_openInterval]
  have h0 := hπ.integrableOn_pi
  have h1 := integrableOn_id_mul_density hπ
  constructor
  · induction x₁ using EReal.rec with
    | bot => exact EReal.bot_lt_coe _
    | coe a =>
      rw [EReal.coe_lt_coe_iff, ← sub_pos]
      have hlin : (fun x ↦ (x - a) * π x) = fun x ↦ x * π x - a * π x := by ext x; ring
      have hdiff : firstMoment (a : EReal) x₂ π - a =
          ∫ x in openInterval (a : EReal) x₂, (x - a) * π x := by
        rw [hlin, integral_sub h1 (h0.const_mul a), integral_const_mul,
          ← firstMoment_def, hπ.integral_eq_one, mul_one]
      rw [hdiff]
      refine setIntegral_pos_of_pos_on hπ.lt (by rw [hlin]; exact h1.sub (h0.const_mul a))
        fun x hx' ↦ mul_pos (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hx'.1)) (hπ.pos_on x hx')
    | top => exact False.elim (not_top_lt hπ.lt)
  · induction x₂ using EReal.rec with
    | bot => exact False.elim (not_lt_bot hπ.lt)
    | coe b =>
      rw [EReal.coe_lt_coe_iff, ← sub_pos]
      have hlin : (fun x ↦ (b - x) * π x) = fun x ↦ b * π x - x * π x := by ext x; ring
      have hdiff : b - firstMoment x₁ (b : EReal) π =
          ∫ x in openInterval x₁ (b : EReal), (b - x) * π x := by
        rw [hlin, integral_sub (h0.const_mul b) h1, integral_const_mul,
          ← firstMoment_def, hπ.integral_eq_one, mul_one]
      rw [hdiff]
      refine setIntegral_pos_of_pos_on hπ.lt (by rw [hlin]; exact (h0.const_mul b).sub h1)
        fun x hx' ↦ mul_pos (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hx'.2)) (hπ.pos_on x hx')
    | top => exact EReal.coe_lt_top _

/-- The stationary variance $m_2 - m_1^2$ of any stationary density on $(x_1, x_2)$ is
strictly positive. -/
theorem stationaryVariance_pos {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    0 < stationaryVariance x₁ x₂ π := by
  rw [stationaryVariance_eq_integral_sq_sub hπ]
  set m₁ := firstMoment x₁ x₂ π
  have hint : IntegrableOn (fun x ↦ (x - m₁) ^ 2 * π x) (openInterval x₁ x₂) := by
    have hexp : (fun x ↦ (x - m₁) ^ 2 * π x) =
        fun x ↦ (x ^ 2 * π x - (2 * m₁) * (x * π x)) + m₁ ^ 2 * π x := by ext x; ring
    rw [hexp]
    exact (hπ.integrableOn_sq_mul_pi.sub
      ((integrableOn_id_mul_density hπ).const_mul (2 * m₁))).add
      (hπ.integrableOn_pi.const_mul (m₁ ^ 2))
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem (measurableSet_openInterval x₁ x₂) fun x hx' ↦
      mul_nonneg (sq_nonneg _) (hπ.pos_on x hx').le) hint]
  have hsub : openInterval x₁ x₂ \ {m₁} ⊆
      Function.support (fun x ↦ (x - m₁) ^ 2 * π x) ∩ openInterval x₁ x₂ :=
    fun x ⟨hx', hne⟩ ↦ ⟨Function.mem_support.mpr
      (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hne)) (hπ.pos_on x hx').ne'), hx'⟩
  have hne_open : (openInterval x₁ x₂ \ {m₁}).Nonempty := by
    obtain ⟨y, hy⟩ := nonempty_openInterval hπ.lt
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_openInterval x₁ x₂).mem_nhds hy)
    by_cases hym : y + r / 2 = m₁
    · refine ⟨y - r / 2, hball ?_, fun hcontra ↦ ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, show y - r / 2 - y = -(r / 2) by ring,
          abs_neg, abs_of_pos (half_pos hr)]
        linarith
      · have hmem : y - r / 2 = m₁ := Set.mem_singleton_iff.mp hcontra
        linarith
    · refine ⟨y + r / 2, hball ?_, hym⟩
      rw [Metric.mem_ball, Real.dist_eq, show y + r / 2 - y = r / 2 by ring,
        abs_of_pos (half_pos hr)]
      linarith
  exact lt_of_lt_of_le (((isOpen_openInterval x₁ x₂).sdiff isClosed_singleton).measure_pos volume
    hne_open) (measure_mono hsub)

/-- Differentiability of the cumulative distribution $\Pi(x) = \int_{x_1}^x \pi(z)\,\mathrm{d}z$
on $(x_1, x_2)$ with derivative $\Pi'(x) = \pi(x)$. -/
theorem hasDerivAt_cdfOn {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) {x : ℝ} (hx : x ∈ openInterval x₁ x₂) :
    HasDerivAt (cdfOn x₁ π) (π x) x :=
  hasDerivAt_setIntegral_openInterval hπ.continuousOn_pi hπ.integrableOn_pi hx

/-- Left-endpoint limit $\lim_{x \to x_1^+} \Pi(x) = 0$ of the cumulative distribution function. -/
theorem tendsto_cdfOn_rightFilter {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    Tendsto (cdfOn x₁ π) (rightFilter x₁) (nhds 0) :=
  tendsto_setIntegral_openInterval_rightFilter hπ.lt hπ.integrableOn_pi

/-- Right-endpoint limit $\lim_{x \to x_2^-} \Pi(x) = 1$ of the cumulative distribution function. -/
theorem tendsto_cdfOn_leftFilter {x₁ x₂ : EReal} {π : ℝ → ℝ}
    (hπ : IsStationaryDensityOn x₁ x₂ π) :
    Tendsto (cdfOn x₁ π) (leftFilter x₂) (nhds 1) := by
  simpa [cdfOn_def, hπ.integral_eq_one] using
    tendsto_setIntegral_openInterval_leftFilter hπ.lt hπ.integrableOn_pi

end StationaryDensitiesAndMoments

end Papers.arxiv_2412_20934

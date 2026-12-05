module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "Conditional uncorrelation
   equals independence", arXiv:2406.01849, https://arxiv.org/abs/2406.01849, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130175. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.TruncatedFirstMoment
public import Papers.arxiv_2406_01849.Conditioning

import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2406_01849.BivariateIndependence
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Uniform.Support

/-!
# Disconnected Mixtures, Discrete Grid Uncorrelation, and Local Small-Rectangle Failure

This module formalizes the disconnected-support uniform mixture and its random-variable
realization, the discrete grid and two-point cumulative uncorrelation characterizations together
with categorical re-coding invariance, and local small-rectangle conditional uncorrelation for
finite-support random variables (`arXiv:2406.01849`).

## Main declarations

* `disconnectedUniformMixture`, `disconnectedUniformMixture_def`,
  `disconnectedUniformMixture_singleton`, `isProbabilityMeasure_disconnectedUniformMixture`,
  `support_disconnectedUniformMixture`, `not_ordConnected_support_disconnectedUniformMixture`,
  `disconnectedUniformMixture_Icc_zero_one`, `disconnectedUniformMixture_ne_of_ne`,
  `disconnectedUniformMixture_Icc_ne_zero_iff`,
  `condSetMean_disconnectedUniformMixture_Icc_eq`,
  `disconnectedUniformMixture_ne_and_condSetMean_Icc_le_eq`.
* `map_mixture_eq_disconnectedUniformMixture`, `map_mixture_eq_withDensity`,
  `integral_cond_mixture_eq_left`, `integral_cond_mixture_eq_right`,
  `exists_disconnectedUniformMixture_realization`.
* `indepFun_iff_condExp_mul_Iic_grid`, `condExp_mul_Iic_eq_of_le_min_left`,
  `condExp_mul_Iic_eq_of_le_min_right`, `indepFun_iff_integral_mul_eq_of_twoPoint`,
  `indepFun_iff_covariance_eq_zero_of_twoPoint`,
  `indepFun_iff_probReal_inter_eq_mul_of_zero_one`, `indepFun_comp_injOn_iff`,
  `abs_pearsonCorr_comp_twoPoint_eq`.
* `exists_scale_condRectCov_eq_zero_of_finiteRange_left`,
  `exists_dependent_finiteRange_locallyUncorrelated_witness`.

## Source correspondence

* `arXiv:2406.01849`: Section 3 Example 1, Section 5 Example 4, and Section 5 Example 7.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_01849

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

/-! ### 1. Disconnected-Support Uniform Mixture and Random-Variable Realization -/

section DisconnectedUniformMixture

private lemma support_smul_of_ne_zero {c : ℝ≥0∞} (hc : c ≠ 0) (μ : Measure ℝ) :
    (c • μ).support = μ.support := by
  ext x; simp [Measure.mem_support_iff, pos_iff_ne_zero, hc]

/-- Convex mixture $p\,\lambda_{[0, 1]} + (1 - p)\,\lambda_{[2, 3]}$ of uniform probability
measures on the separated unit intervals $[0, 1]$ and $[2, 3]$. -/
def disconnectedUniformMixture (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • TauCeti.Probability.uniformMeasure 0 1 +
    ENNReal.ofReal (1 - p) • TauCeti.Probability.uniformMeasure 2 3

/-- Definitional expansion of `disconnectedUniformMixture`. -/
theorem disconnectedUniformMixture_def (p : ℝ) :
    disconnectedUniformMixture p =
      ENNReal.ofReal p • TauCeti.Probability.uniformMeasure 0 1 +
        ENNReal.ofReal (1 - p) • TauCeti.Probability.uniformMeasure 2 3 := by rfl

/-- `disconnectedUniformMixture p` assigns zero mass to every singleton `{x}`. -/
@[simp, grind =]
theorem disconnectedUniformMixture_singleton (p x : ℝ) :
    disconnectedUniformMixture p {x} = 0 := by
  have hunif0 : ∀ a b : ℝ, TauCeti.Probability.uniformMeasure a b {x} = 0 := fun a b ↦ by
    rw [TauCeti.Probability.uniformMeasure_apply,
      measure_mono_null Set.inter_subset_left (measure_singleton x), mul_zero]
  rw [disconnectedUniformMixture_def, FunLike.coe_add, Pi.add_apply, _root_.smul_apply,
    _root_.smul_apply, smul_eq_mul, smul_eq_mul, hunif0, hunif0, mul_zero, mul_zero, add_zero]

/-- For every $p \in (0, 1)$, `disconnectedUniformMixture p` is a Borel probability measure
on `ℝ`. -/
theorem isProbabilityMeasure_disconnectedUniformMixture {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (disconnectedUniformMixture p) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 2 3) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  refine ⟨?_⟩
  rw [disconnectedUniformMixture_def, FunLike.coe_add, Pi.add_apply, _root_.smul_apply,
    _root_.smul_apply, smul_eq_mul, smul_eq_mul, measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add hp.1.le (sub_nonneg.mpr hp.2.le), add_sub_cancel, ENNReal.ofReal_one]

/-- For $p \in (0, 1)$, the topological support of `disconnectedUniformMixture p` is
`[0, 1] ∪ [2, 3]`. -/
@[simp, grind =]
theorem support_disconnectedUniformMixture {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (disconnectedUniformMixture p).support = Set.Icc 0 1 ∪ Set.Icc 2 3 := by
  rw [disconnectedUniformMixture_def, Measure.support_add,
    support_smul_of_ne_zero (ENNReal.ofReal_pos.mpr hp.1).ne',
    support_smul_of_ne_zero (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp.2)).ne',
    TauCeti.Probability.support_uniformMeasure zero_lt_one,
    TauCeti.Probability.support_uniformMeasure (by norm_num : (2 : ℝ) < 3)]

/-- For $p \in (0, 1)$, the topological support of `disconnectedUniformMixture p` is not
order-connected in `ℝ`. -/
theorem not_ordConnected_support_disconnectedUniformMixture {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) : ¬ OrdConnected (disconnectedUniformMixture p).support := by
  rw [support_disconnectedUniformMixture hp]; intro hord
  have hmem : (3 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∪ Set.Icc 2 3 :=
    hord.out (Or.inl ⟨le_rfl, zero_le_one⟩) (Or.inr ⟨by norm_num, le_rfl⟩)
      ⟨by norm_num, by norm_num⟩
  rcases hmem with ⟨_, h1⟩ | ⟨h2, _⟩ <;> linarith

/-- For $p \in (0, 1)$, `(disconnectedUniformMixture p).real [0, 1] = p`. -/
@[simp, grind =]
theorem disconnectedUniformMixture_Icc_zero_one {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (disconnectedUniformMixture p).real (Set.Icc 0 1) = p := by
  have hunif1 : TauCeti.Probability.uniformMeasure 0 1 (Set.Icc 0 1) = 1 := by
    rw [TauCeti.Probability.uniformMeasure_apply,
      Set.inter_eq_right.mpr Set.Ioc_subset_Icc_self, Real.volume_Ioc]; norm_num
  have hunif2 : TauCeti.Probability.uniformMeasure 2 3 (Set.Icc 0 1) = 0 := by
    have hdisj : Set.Icc (0 : ℝ) 1 ∩ Set.Ioc 2 3 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc, Set.mem_empty_iff_false,
        iff_false, not_and]; intro hx h2 _; linarith [hx.2]
    rw [TauCeti.Probability.uniformMeasure_apply, hdisj, measure_empty, mul_zero]
  rw [measureReal_def, disconnectedUniformMixture_def, FunLike.coe_add, Pi.add_apply,
    _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul, hunif1, hunif2, mul_one,
    mul_zero, add_zero, ENNReal.toReal_ofReal hp.1.le]

/-- Distinct mixing weights $p \ne q$ in $(0, 1)$ define distinct probability measures
`disconnectedUniformMixture p ≠ disconnectedUniformMixture q`. -/
theorem disconnectedUniformMixture_ne_of_ne {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p ≠ q) :
    disconnectedUniformMixture p ≠ disconnectedUniformMixture q := by
  intro heq; apply hpq
  rw [← disconnectedUniformMixture_Icc_zero_one hp, ← disconnectedUniformMixture_Icc_zero_one hq,
    heq]

/-- For $p, q \in (0, 1)$ and any compact interval $[a, b]$, `disconnectedUniformMixture p` and
`disconnectedUniformMixture q` assign nonzero mass to `[a, b]` simultaneously. -/
theorem disconnectedUniformMixture_Icc_ne_zero_iff {p q a b : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    disconnectedUniformMixture p (Set.Icc a b) ≠ 0 ↔
      disconnectedUniformMixture q (Set.Icc a b) ≠ 0 := by
  have hiff : ∀ {r : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 →
      (disconnectedUniformMixture r (Set.Icc a b) ≠ 0 ↔
        TauCeti.Probability.uniformMeasure 0 1 (Set.Icc a b) ≠ 0 ∨
          TauCeti.Probability.uniformMeasure 2 3 (Set.Icc a b) ≠ 0) := fun {r} hr ↦ by
    have hr1 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr.1).ne'
    have hr2 : ENNReal.ofReal (1 - r) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hr.2)).ne'
    rw [disconnectedUniformMixture_def, FunLike.coe_add, Pi.add_apply, _root_.smul_apply,
      _root_.smul_apply, smul_eq_mul, smul_eq_mul, Ne, add_eq_zero, not_and_or, mul_eq_zero,
      mul_eq_zero]
    tauto
  rw [hiff hp, hiff hq]

private lemma condSetMean_smul_of_pos {c : ℝ} (hc : 0 < c) (μ : Measure ℝ) (A : Set ℝ) :
    condSetMean (ENNReal.ofReal c • μ) A = condSetMean μ A := by
  rw [condSetMean_eq_div_measureReal, condSetMean_eq_div_measureReal, Measure.restrict_smul,
    integral_smul_measure, measureReal_def, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ← measureReal_def,
    mul_div_mul_left _ _ hc.ne']

/-- For $p, q \in (0, 1)$, $\varepsilon \in (0, 1)$, and any interval $[a, b]$ with
$b - a \le \varepsilon$, `condSetMean (disconnectedUniformMixture p) [a, b]` equals
`condSetMean (disconnectedUniformMixture q) [a, b]`. -/
theorem condSetMean_disconnectedUniformMixture_Icc_eq {p q ε a b : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hlen : b - a ≤ ε) :
    condSetMean (disconnectedUniformMixture p) (Set.Icc a b) =
      condSetMean (disconnectedUniformMixture q) (Set.Icc a b) := by
  have hrestrict_zero : ∀ {u v : ℝ}, Set.Icc a b ∩ Set.Ioc u v = ∅ →
      (TauCeti.Probability.uniformMeasure u v).restrict (Set.Icc a b) = 0 := fun hdisj ↦ by
    rw [Measure.restrict_eq_zero, TauCeti.Probability.uniformMeasure_apply, hdisj, measure_empty,
      mul_zero]
  have hmean_restrict : ∀ (μ ν : Measure ℝ), μ.restrict (Set.Icc a b) = ν.restrict (Set.Icc a b) →
      condSetMean μ (Set.Icc a b) = condSetMean ν (Set.Icc a b) := fun μ ν hrest ↦ by
    have hm : μ (Set.Icc a b) = ν (Set.Icc a b) := by
      rw [← Measure.restrict_apply_univ (μ := μ), ← Measure.restrict_apply_univ (μ := ν), hrest]
    rw [condSetMean_def, condSetMean_def, ProbabilityTheory.cond, ProbabilityTheory.cond,
      hrest, hm]
  rcases le_or_gt a 1 with ha1 | ha1
  · have hdisj23 : Set.Icc a b ∩ Set.Ioc 2 3 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc, Set.mem_empty_iff_false,
        iff_false, not_and]; intro hx h2 _; linarith [hx.2, hε.2]
    have h1 : ∀ {r : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 →
        condSetMean (disconnectedUniformMixture r) (Set.Icc a b) =
          condSetMean (TauCeti.Probability.uniformMeasure 0 1) (Set.Icc a b) := fun {r} hr ↦ by
      rw [← condSetMean_smul_of_pos hr.1 (TauCeti.Probability.uniformMeasure 0 1)]
      apply hmean_restrict
      simp only [disconnectedUniformMixture_def, Measure.restrict_add, Measure.restrict_smul,
        hrestrict_zero hdisj23, smul_zero, add_zero]
    rw [h1 hp, h1 hq]
  · have hdisj01 : Set.Icc a b ∩ Set.Ioc 0 1 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioc, Set.mem_empty_iff_false,
        iff_false, not_and]; intro hx _ h1; linarith [hx.1]
    have h2 : ∀ {r : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 →
        condSetMean (disconnectedUniformMixture r) (Set.Icc a b) =
          condSetMean (TauCeti.Probability.uniformMeasure 2 3) (Set.Icc a b) := fun {r} hr ↦ by
      rw [← condSetMean_smul_of_pos (sub_pos.mpr hr.2) (TauCeti.Probability.uniformMeasure 2 3)]
      apply hmean_restrict
      simp only [disconnectedUniformMixture_def, Measure.restrict_add, Measure.restrict_smul,
        hrestrict_zero hdisj01, smul_zero, zero_add]
    rw [h2 hp, h2 hq]

/-- For distinct mixing weights $p \ne q$ in $(0, 1)$ and any scale $\varepsilon \in (0, 1)$,
`disconnectedUniformMixture p` and `disconnectedUniformMixture q` are distinct Borel probability
measures whose positive-mass domains and conditional means coincide on every compact interval
$[a, b]$ of length $0 < b - a \le \varepsilon$. -/
theorem disconnectedUniformMixture_ne_and_condSetMean_Icc_le_eq {p q ε : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p ≠ q)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    disconnectedUniformMixture p ≠ disconnectedUniformMixture q ∧
      ∀ a b : ℝ, a < b → b - a ≤ ε →
        (disconnectedUniformMixture p (Set.Icc a b) ≠ 0 ↔
          disconnectedUniformMixture q (Set.Icc a b) ≠ 0) ∧
        condSetMean (disconnectedUniformMixture p) (Set.Icc a b) =
          condSetMean (disconnectedUniformMixture q) (Set.Icc a b) :=
  ⟨disconnectedUniformMixture_ne_of_ne hp hq hpq, fun _ _ _ hlen ↦
    ⟨disconnectedUniformMixture_Icc_ne_zero_iff hp hq,
      condSetMean_disconnectedUniformMixture_Icc_eq hp hq hε hlen⟩⟩

private lemma mixture_ae_zero_or_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hZ1 : P (Z ⁻¹' {1}) = ENNReal.ofReal p)
    (hZ0 : P (Z ⁻¹' {0}) = ENNReal.ofReal (1 - p)) : ∀ᵐ ω ∂P, Z ω = 0 ∨ Z ω = 1 := by
  have hsum : P (Z ⁻¹' {0} ∪ Z ⁻¹' {1}) = 1 := by
    rw [measure_union ((Set.disjoint_singleton.mpr zero_ne_one).preimage Z)
      (hZ (measurableSet_singleton 1)), hZ0, hZ1,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hp.2.le) hp.1.le]
    norm_num
  have hcompl : P (Z ⁻¹' {0} ∪ Z ⁻¹' {1})ᶜ = 0 := by
    rw [measure_compl ((hZ (measurableSet_singleton 0)).union (hZ (measurableSet_singleton 1)))
      (measure_ne_top P _), hsum, measure_univ, tsub_self]
  rw [ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) hcompl
  simpa [Set.mem_compl_iff, Set.mem_union, not_or] using hω

private lemma mixture_preimage_eq_cond_union {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ Z : Ω → ℝ} (hX₂ : Measurable X₂)
    (hZ : Measurable Z) (hindep : iIndepFun ![X₁, X₂, Z] P) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hZ1 : P (Z ⁻¹' {1}) = ENNReal.ofReal p)
    (hZ0 : P (Z ⁻¹' {0}) = ENNReal.ofReal (1 - p)) {S : Set ℝ} (hS : MeasurableSet S) :
    P ((fun ω ↦ Z ω * X₁ ω + (1 - Z ω) * X₂ ω) ⁻¹' S) =
      ENNReal.ofReal p * P (X₁ ⁻¹' S) + ENNReal.ofReal (1 - p) * P (X₂ ⁻¹' S) := by
  set X : Ω → ℝ := fun ω ↦ Z ω * X₁ ω + (1 - Z ω) * X₂ ω
  have hX_ae_eq : X ⁻¹' S =ᵐ[P] (Z ⁻¹' {1} ∩ X₁ ⁻¹' S) ∪ (Z ⁻¹' {0} ∩ X₂ ⁻¹' S) :=
    (mixture_ae_zero_or_one hZ hp hZ1 hZ0).mono fun ω hω ↦ by
      rcases hω with h0 | h1
      · simp [X, h0]
      · simp [X, h1]
  have hdisj : Disjoint (Z ⁻¹' {1} ∩ X₁ ⁻¹' S) (Z ⁻¹' {0} ∩ X₂ ⁻¹' S) :=
    Set.disjoint_left.mpr fun _ h1 h0 ↦ one_ne_zero (h1.1.symm.trans h0.1)
  have h13 : Z ⟂ᵢ[P] X₁ := (hindep.indepFun (by decide : (2 : Fin 3) ≠ 0)).congr .rfl .rfl
  have h23 : Z ⟂ᵢ[P] X₂ := (hindep.indepFun (by decide : (2 : Fin 3) ≠ 1)).congr .rfl .rfl
  rw [measure_congr hX_ae_eq, measure_union hdisj ((hZ (measurableSet_singleton 0)).inter (hX₂ hS)),
    h13.measure_inter_preimage_eq_mul {1} S (measurableSet_singleton 1) hS,
    h23.measure_inter_preimage_eq_mul {0} S (measurableSet_singleton 0) hS, hZ1, hZ0]

/-- The Bernoulli mixture `X = Z * X₁ + (1 - Z) * X₂` of independent `X₁ ~ Unif(0, 1)`,
`X₂ ~ Unif(2, 3)`, and `Z ~ Ber(1, 0, p)` has pushforward law `disconnectedUniformMixture p`. -/
theorem map_mixture_eq_disconnectedUniformMixture {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ Z : Ω → ℝ} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hZ : Measurable Z) (hindep : iIndepFun ![X₁, X₂, Z] P)
    (hmap₁ : P.map X₁ = TauCeti.Probability.uniformMeasure 0 1)
    (hmap₂ : P.map X₂ = TauCeti.Probability.uniformMeasure 2 3) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hZ1 : P (Z ⁻¹' {1}) = ENNReal.ofReal p)
    (hZ0 : P (Z ⁻¹' {0}) = ENNReal.ofReal (1 - p)) :
    P.map (fun ω ↦ Z ω * X₁ ω + (1 - Z ω) * X₂ ω) = disconnectedUniformMixture p := by
  have hX : Measurable (fun ω ↦ Z ω * X₁ ω + (1 - Z ω) * X₂ ω) :=
    (hZ.mul hX₁).add ((measurable_const.sub hZ).mul hX₂)
  ext S hS
  rw [Measure.map_apply hX hS, mixture_preimage_eq_cond_union hX₂ hZ hindep hp hZ1 hZ0 hS,
    ← Measure.map_apply hX₁ hS, ← Measure.map_apply hX₂ hS, hmap₁, hmap₂,
    disconnectedUniformMixture_def]
  simp [smul_eq_mul]

/-- The pushforward law of `X = Z * X₁ + (1 - Z) * X₂` admits the explicit Lebesgue density
`f_p(t) = p * 1_{[0, 1]}(t) + (1 - p) * 1_{[2, 3]}(t)`. -/
theorem map_mixture_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ Z : Ω → ℝ} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hZ : Measurable Z) (hindep : iIndepFun ![X₁, X₂, Z] P)
    (hmap₁ : P.map X₁ = TauCeti.Probability.uniformMeasure 0 1)
    (hmap₂ : P.map X₂ = TauCeti.Probability.uniformMeasure 2 3) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hZ1 : P (Z ⁻¹' {1}) = ENNReal.ofReal p)
    (hZ0 : P (Z ⁻¹' {0}) = ENNReal.ofReal (1 - p)) :
    P.map (fun ω ↦ Z ω * X₁ ω + (1 - Z ω) * X₂ ω) =
      volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal
        (p * (Set.Icc 0 1).indicator 1 t + (1 - p) * (Set.Icc 2 3).indicator 1 t)) := by
  rw [map_mixture_eq_disconnectedUniformMixture hX₁ hX₂ hZ hindep hmap₁ hmap₂ hp hZ1 hZ0]
  have hunif_wd : ∀ a b : ℝ, a < b → TauCeti.Probability.uniformMeasure a b =
      volume.withDensity (fun t ↦ ENNReal.ofReal ((b - a)⁻¹ * (Set.Icc a b).indicator 1 t)) := by
    intro a b hab
    rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
    refine withDensity_congr_ae (ae_iff.mpr (measure_mono_null (fun t ht ↦ ?_)
      ((Set.toFinite ({a, b} : Set ℝ)).countable.measure_zero volume)))
    by_contra htab
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at htab
    apply ht
    dsimp only
    rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]
    have hmem : t ∈ Set.Ioc a b ↔ t ∈ Set.Icc a b := by
      simp only [Set.mem_Ioc, Set.mem_Icc, le_iff_lt_or_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_right (Ne.symm htab.1), h2⟩⟩
    by_cases hIoc : t ∈ Set.Ioc a b
    · rw [TauCeti.Probability.uniformPDFReal_of_mem hIoc, Set.indicator_of_mem (hmem.mp hIoc),
        Pi.one_apply, mul_one]
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hIoc,
        Set.indicator_of_notMem (mt hmem.mpr hIoc), mul_zero]
  rw [disconnectedUniformMixture_def, hunif_wd 0 1 zero_lt_one, hunif_wd 2 3 (by norm_num)]
  ext S hS
  have hm1 : Measurable fun t : ℝ ↦ ENNReal.ofReal ((1 - 0 : ℝ)⁻¹ * (Set.Icc 0 1).indicator 1 t) :=
    (measurable_const.mul (measurable_one.indicator measurableSet_Icc)).ennreal_ofReal
  have hm2 : Measurable fun t : ℝ ↦ ENNReal.ofReal ((3 - 2 : ℝ)⁻¹ * (Set.Icc 2 3).indicator 1 t) :=
    (measurable_const.mul (measurable_one.indicator measurableSet_Icc)).ennreal_ofReal
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, withDensity_apply _ hS,
    withDensity_apply _ hS, withDensity_apply _ hS, ← lintegral_const_mul _ hm1,
    ← lintegral_const_mul _ hm2, ← lintegral_add_left (hm1.const_mul _)]
  refine setLIntegral_congr_fun hS (fun t _ ↦ ?_)
  have hi1 : 0 ≤ (1 - 0 : ℝ)⁻¹ * (Set.Icc 0 1).indicator 1 t :=
    mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t)
  have hi2 : 0 ≤ (3 - 2 : ℝ)⁻¹ * (Set.Icc 2 3).indicator 1 t :=
    mul_nonneg (by norm_num) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t)
  change ENNReal.ofReal p * ENNReal.ofReal ((1 - 0 : ℝ)⁻¹ * (Set.Icc 0 1).indicator 1 t) +
      ENNReal.ofReal (1 - p) * ENNReal.ofReal ((3 - 2 : ℝ)⁻¹ * (Set.Icc 2 3).indicator 1 t) =
    ENNReal.ofReal (p * (Set.Icc 0 1).indicator 1 t + (1 - p) * (Set.Icc 2 3).indicator 1 t)
  rw [← ENNReal.ofReal_mul hp.1.le, ← ENNReal.ofReal_mul (sub_nonneg.mpr hp.2.le),
    ← ENNReal.ofReal_add (mul_nonneg hp.1.le hi1) (mul_nonneg (sub_nonneg.mpr hp.2.le) hi2)]
  norm_num

private lemma mixture_cond_map_eq_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ Z : Ω → ℝ} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hZ : Measurable Z) (hindep : iIndepFun ![X₁, X₂, Z] P)
    (hmap₂ : P.map X₂ = TauCeti.Probability.uniformMeasure 2 3) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hZ1 : P (Z ⁻¹' {1}) = ENNReal.ofReal p)
    (hZ0 : P (Z ⁻¹' {0}) = ENNReal.ofReal (1 - p)) {A : Set ℝ} (hA : MeasurableSet A)
    (hA_sub : A ⊆ Set.Icc 0 1) :
    (P[|(fun ω ↦ Z ω * X₁ ω + (1 - Z ω) * X₂ ω) ⁻¹' A]).map
        (fun ω ↦ Z ω * X₁ ω + (1 - Z ω) * X₂ ω) =
      (P[|X₁ ⁻¹' A]).map X₁ := by
  set X : Ω → ℝ := fun ω ↦ Z ω * X₁ ω + (1 - Z ω) * X₂ ω
  have hX : Measurable X := (hZ.mul hX₁).add ((measurable_const.sub hZ).mul hX₂)
  have hA2 : P (X₂ ⁻¹' A) = 0 := by
    have hdisj : A ∩ Set.Ioc 2 3 = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨ht, h2, _⟩ ↦
      by linarith [(hA_sub ht).2]
    rw [← Measure.map_apply hX₂ hA, hmap₂, TauCeti.Probability.uniformMeasure_apply, hdisj,
      measure_empty, mul_zero]
  ext S hS
  have hSA2 : P (X₂ ⁻¹' (A ∩ S)) = 0 := measure_mono_null (fun _ hx ↦ hx.1) hA2
  rw [Measure.map_apply hX hS, Measure.map_apply hX₁ hS, cond_apply' (hX hS), cond_apply' (hX₁ hS),
    ← Set.preimage_inter, ← Set.preimage_inter,
    mixture_preimage_eq_cond_union hX₂ hZ hindep hp hZ1 hZ0 hA,
    mixture_preimage_eq_cond_union hX₂ hZ hindep hp hZ1 hZ0 (hA.inter hS), hA2, hSA2]
  simp only [mul_zero, add_zero]
  rw [ENNReal.mul_inv (.inl (ENNReal.ofReal_pos.mpr hp.1).ne') (.inl ENNReal.ofReal_ne_top),
    mul_mul_mul_comm,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp.1).ne' ENNReal.ofReal_ne_top, one_mul]

private lemma mixture_cond_map_eq_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ Z : Ω → ℝ} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hZ : Measurable Z) (hindep : iIndepFun ![X₁, X₂, Z] P)
    (hmap₁ : P.map X₁ = TauCeti.Probability.uniformMeasure 0 1) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hZ1 : P (Z ⁻¹' {1}) = ENNReal.ofReal p)
    (hZ0 : P (Z ⁻¹' {0}) = ENNReal.ofReal (1 - p)) {B : Set ℝ} (hB : MeasurableSet B)
    (hB_sub : B ⊆ Set.Icc 2 3) :
    (P[|(fun ω ↦ Z ω * X₁ ω + (1 - Z ω) * X₂ ω) ⁻¹' B]).map
        (fun ω ↦ Z ω * X₁ ω + (1 - Z ω) * X₂ ω) =
      (P[|X₂ ⁻¹' B]).map X₂ := by
  set X : Ω → ℝ := fun ω ↦ Z ω * X₁ ω + (1 - Z ω) * X₂ ω
  have hX : Measurable X := (hZ.mul hX₁).add ((measurable_const.sub hZ).mul hX₂)
  have hB1 : P (X₁ ⁻¹' B) = 0 := by
    have hdisj : B ∩ Set.Ioc 0 1 = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨ht, _, h1⟩ ↦
      by linarith [(hB_sub ht).1]
    rw [← Measure.map_apply hX₁ hB, hmap₁, TauCeti.Probability.uniformMeasure_apply, hdisj,
      measure_empty, mul_zero]
  ext S hS
  have hSB1 : P (X₁ ⁻¹' (B ∩ S)) = 0 := measure_mono_null (fun _ hx ↦ hx.1) hB1
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  rw [Measure.map_apply hX hS, Measure.map_apply hX₂ hS, cond_apply' (hX hS), cond_apply' (hX₂ hS),
    ← Set.preimage_inter, ← Set.preimage_inter,
    mixture_preimage_eq_cond_union hX₂ hZ hindep hp hZ1 hZ0 hB,
    mixture_preimage_eq_cond_union hX₂ hZ hindep hp hZ1 hZ0 (hB.inter hS), hB1, hSB1]
  simp only [mul_zero, zero_add]
  rw [ENNReal.mul_inv (.inl (ENNReal.ofReal_pos.mpr hq).ne') (.inl ENNReal.ofReal_ne_top),
    mul_mul_mul_comm,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top, one_mul]

/-- For every Borel set `A ⊆ [0, 1]`, the conditional expectation `E[X | X ∈ A]` of the
disconnected mixture `X = Z * X₁ + (1 - Z) * X₂` equals `E[X₁ | X₁ ∈ A]`. -/
theorem integral_cond_mixture_eq_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ Z : Ω → ℝ} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hZ : Measurable Z) (hindep : iIndepFun ![X₁, X₂, Z] P)
    (hmap₂ : P.map X₂ = TauCeti.Probability.uniformMeasure 2 3) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hZ1 : P (Z ⁻¹' {1}) = ENNReal.ofReal p)
    (hZ0 : P (Z ⁻¹' {0}) = ENNReal.ofReal (1 - p)) {A : Set ℝ} (hA : MeasurableSet A)
    (hA_sub : A ⊆ Set.Icc 0 1) :
    (P[|(fun ω ↦ Z ω * X₁ ω + (1 - Z ω) * X₂ ω) ⁻¹' A])[fun ω ↦
        Z ω * X₁ ω + (1 - Z ω) * X₂ ω] =
      (P[|X₁ ⁻¹' A])[X₁] := by
  set X : Ω → ℝ := fun ω ↦ Z ω * X₁ ω + (1 - Z ω) * X₂ ω
  have hX : Measurable X := (hZ.mul hX₁).add ((measurable_const.sub hZ).mul hX₂)
  rw [← integral_map (f := fun x : ℝ ↦ x) hX.aemeasurable aestronglyMeasurable_id,
    ← integral_map (f := fun x : ℝ ↦ x) hX₁.aemeasurable aestronglyMeasurable_id,
    mixture_cond_map_eq_left hX₁ hX₂ hZ hindep hmap₂ hp hZ1 hZ0 hA hA_sub]

/-- For every Borel set `B ⊆ [2, 3]`, the conditional expectation `E[X | X ∈ B]` of the
disconnected mixture `X = Z * X₁ + (1 - Z) * X₂` equals `E[X₂ | X₂ ∈ B]`. -/
theorem integral_cond_mixture_eq_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ Z : Ω → ℝ} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hZ : Measurable Z) (hindep : iIndepFun ![X₁, X₂, Z] P)
    (hmap₁ : P.map X₁ = TauCeti.Probability.uniformMeasure 0 1) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hZ1 : P (Z ⁻¹' {1}) = ENNReal.ofReal p)
    (hZ0 : P (Z ⁻¹' {0}) = ENNReal.ofReal (1 - p)) {B : Set ℝ} (hB : MeasurableSet B)
    (hB_sub : B ⊆ Set.Icc 2 3) :
    (P[|(fun ω ↦ Z ω * X₁ ω + (1 - Z ω) * X₂ ω) ⁻¹' B])[fun ω ↦
        Z ω * X₁ ω + (1 - Z ω) * X₂ ω] =
      (P[|X₂ ⁻¹' B])[X₂] := by
  set X : Ω → ℝ := fun ω ↦ Z ω * X₁ ω + (1 - Z ω) * X₂ ω
  have hX : Measurable X := (hZ.mul hX₁).add ((measurable_const.sub hZ).mul hX₂)
  rw [← integral_map (f := fun x : ℝ ↦ x) hX.aemeasurable aestronglyMeasurable_id,
    ← integral_map (f := fun x : ℝ ↦ x) hX₂.aemeasurable aestronglyMeasurable_id,
    mixture_cond_map_eq_right hX₁ hX₂ hZ hindep hmap₁ hp hZ1 hZ0 hB hB_sub]

/-- Concrete product-space realization: for any distinct `p ≠ q` in `(0, 1)` and any scale
`ε ∈ (0, 1)`, there exists a probability space supporting independent `(X₁, X₂, Z)` with
`X₁ ~ Unif(0, 1)`, `X₂ ~ Unif(2, 3)`, and `Z ~ Ber(1, 0, p)` (resp. `Ber(1, 0, q)`), such that
`X = Z * X₁ + (1 - Z) * X₂` has distinct pushforward laws `P.map X ≠ Q.map X` while sharing
identical positive-measure interval domains and conditional expectations on
`{[a, b] | a < b, b - a ≤ ε}`. -/
theorem exists_disconnectedUniformMixture_realization {p q ε : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hpq : p ≠ q) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P Q : Measure Ω) (X₁ X₂ Z : Ω → ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      Measurable X₁ ∧ Measurable X₂ ∧ Measurable Z ∧
      iIndepFun ![X₁, X₂, Z] P ∧ iIndepFun ![X₁, X₂, Z] Q ∧
      P.map X₁ = TauCeti.Probability.uniformMeasure 0 1 ∧
      P.map X₂ = TauCeti.Probability.uniformMeasure 2 3 ∧
      Q.map X₁ = TauCeti.Probability.uniformMeasure 0 1 ∧
      Q.map X₂ = TauCeti.Probability.uniformMeasure 2 3 ∧
      P (Z ⁻¹' {1}) = ENNReal.ofReal p ∧ P (Z ⁻¹' {0}) = ENNReal.ofReal (1 - p) ∧
      Q (Z ⁻¹' {1}) = ENNReal.ofReal q ∧ Q (Z ⁻¹' {0}) = ENNReal.ofReal (1 - q) ∧
      (let X := fun ω ↦ Z ω * X₁ ω + (1 - Z ω) * X₂ ω
      P.map X ≠ Q.map X ∧
      ∀ a b : ℝ, a < b → b - a ≤ ε →
        (P (X ⁻¹' Set.Icc a b) ≠ 0 ↔ Q (X ⁻¹' Set.Icc a b) ≠ 0) ∧
        (P[|X ⁻¹' Set.Icc a b])[X] = (Q[|X ⁻¹' Set.Icc a b])[X]) := by
  let Ω := Fin 3 → ℝ
  let μ (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) : Fin 3 → Measure ℝ :=
    ![TauCeti.Probability.uniformMeasure 0 1, TauCeti.Probability.uniformMeasure 2 3,
      bernoulliMeasure (1 : ℝ) 0 ⟨r, hr.1.le, hr.2.le⟩]
  have hprob : ∀ r (hr : r ∈ Set.Ioo (0 : ℝ) 1) i, IsProbabilityMeasure (μ r hr i) :=
    fun r hr i ↦ by
      fin_cases i
      · exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
      · exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
      · exact inferInstanceAs
          (IsProbabilityMeasure (bernoulliMeasure (1 : ℝ) 0 ⟨r, hr.1.le, hr.2.le⟩))
  let P : Measure Ω := Measure.pi (μ p hp)
  let Q : Measure Ω := Measure.pi (μ q hq)
  let X₁ : Ω → ℝ := fun ω ↦ ω 0
  let X₂ : Ω → ℝ := fun ω ↦ ω 1
  let Z : Ω → ℝ := fun ω ↦ ω 2
  have hX₁ : Measurable X₁ := measurable_pi_apply 0
  have hX₂ : Measurable X₂ := measurable_pi_apply 1
  have hZ : Measurable Z := measurable_pi_apply 2
  have hprobP : IsProbabilityMeasure P := by have := hprob p hp; infer_instance
  have hprobQ : IsProbabilityMeasure Q := by have := hprob q hq; infer_instance
  have hind : ∀ r (hr : r ∈ Set.Ioo (0 : ℝ) 1), (∀ i, IsProbabilityMeasure (μ r hr i)) →
      iIndepFun ![X₁, X₂, Z] (Measure.pi (μ r hr)) := fun r hr _ ↦
    (iIndepFun_pi (μ := μ r hr) (fun _ ↦ aemeasurable_id)).congr fun i ↦
      .of_forall fun ω ↦ by fin_cases i <;> rfl
  have hmap1 : ∀ r (hr : r ∈ Set.Ioo (0 : ℝ) 1), (∀ i, IsProbabilityMeasure (μ r hr i)) →
      (Measure.pi (μ r hr)).map X₁ = TauCeti.Probability.uniformMeasure 0 1 := fun r hr _ ↦
    (measurePreserving_eval (μ r hr) 0).map_eq
  have hmap2 : ∀ r (hr : r ∈ Set.Ioo (0 : ℝ) 1), (∀ i, IsProbabilityMeasure (μ r hr i)) →
      (Measure.pi (μ r hr)).map X₂ = TauCeti.Probability.uniformMeasure 2 3 := fun r hr _ ↦
    (measurePreserving_eval (μ r hr) 1).map_eq
  have hZ1_eq : ∀ r (hr : r ∈ Set.Ioo (0 : ℝ) 1), (∀ i, IsProbabilityMeasure (μ r hr i)) →
      (Measure.pi (μ r hr)) (Z ⁻¹' {1}) = ENNReal.ofReal r := fun r hr _ ↦ by
    rw [← Measure.map_apply hZ (measurableSet_singleton 1),
      (measurePreserving_eval (μ r hr) 2).map_eq]
    change bernoulliMeasure (1 : ℝ) 0 ⟨r, hr.1.le, hr.2.le⟩ {1} = ENNReal.ofReal r
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton 1) rfl one_ne_zero.symm,
      ENNReal.coe_nnreal_eq]; rfl
  have hZ0_eq : ∀ r (hr : r ∈ Set.Ioo (0 : ℝ) 1), (∀ i, IsProbabilityMeasure (μ r hr i)) →
      (Measure.pi (μ r hr)) (Z ⁻¹' {0}) = ENNReal.ofReal (1 - r) := fun r hr _ ↦ by
    rw [← Measure.map_apply hZ (measurableSet_singleton 0),
      (measurePreserving_eval (μ r hr) 2).map_eq]
    change bernoulliMeasure (1 : ℝ) 0 ⟨r, hr.1.le, hr.2.le⟩ {0} = ENNReal.ofReal (1 - r)
    rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton 0) one_ne_zero rfl,
      ENNReal.coe_nnreal_eq]
    simp [unitInterval.coe_symm_eq]
  let X : Ω → ℝ := fun ω ↦ Z ω * X₁ ω + (1 - Z ω) * X₂ ω
  have hX : Measurable X := (hZ.mul hX₁).add ((measurable_const.sub hZ).mul hX₂)
  have hmapPX : P.map X = disconnectedUniformMixture p :=
    map_mixture_eq_disconnectedUniformMixture hX₁ hX₂ hZ (hind p hp (hprob p hp))
      (hmap1 p hp (hprob p hp)) (hmap2 p hp (hprob p hp)) hp (hZ1_eq p hp (hprob p hp))
      (hZ0_eq p hp (hprob p hp))
  have hmapQX : Q.map X = disconnectedUniformMixture q :=
    map_mixture_eq_disconnectedUniformMixture hX₁ hX₂ hZ (hind q hq (hprob q hq))
      (hmap1 q hq (hprob q hq)) (hmap2 q hq (hprob q hq)) hq (hZ1_eq q hq (hprob q hq))
      (hZ0_eq q hq (hprob q hq))
  obtain ⟨hne, hlocal⟩ := disconnectedUniformMixture_ne_and_condSetMean_Icc_le_eq hp hq hpq hε
  refine ⟨Ω, inferInstance, P, Q, X₁, X₂, Z, hprobP, hprobQ, hX₁, hX₂, hZ,
    hind p hp (hprob p hp), hind q hq (hprob q hq), hmap1 p hp (hprob p hp),
    hmap2 p hp (hprob p hp), hmap1 q hq (hprob q hq), hmap2 q hq (hprob q hq),
    hZ1_eq p hp (hprob p hp), hZ0_eq p hp (hprob p hp), hZ1_eq q hq (hprob q hq),
    hZ0_eq q hq (hprob q hq), ?_, fun a b hab hlen ↦ ?_⟩
  · rw [hmapPX, hmapQX]; exact hne
  · obtain ⟨hdom, hmean⟩ := hlocal a b hab hlen
    rw [← hmapPX, ← hmapQX, Measure.map_apply hX measurableSet_Icc,
      Measure.map_apply hX measurableSet_Icc] at hdom
    have hmean_rw : ∀ (κ : Measure Ω),
        (κ[|X ⁻¹' Set.Icc a b])[X] = condSetMean (κ.map X) (Set.Icc a b) := fun κ ↦ by
      rw [condSetMean_def, ← integral_map (f := fun x : ℝ ↦ x) hX.aemeasurable
        aestronglyMeasurable_id,
        ProbabilityTheory.map_cond_preimage hX one_ne_zero ENNReal.one_ne_top
          (fun _ hS ↦ by rw [one_mul, Measure.map_apply hX hS]) measurableSet_Icc]
    rw [hmean_rw P, hmean_rw Q, hmapPX, hmapQX]
    exact ⟨hdom, hmean⟩

end DisconnectedUniformMixture

/-! ### 2. Finite Discrete Grids, Two-Point Laws, and Categorical Re-Coding -/

section DiscreteGridAndTwoPoint

private lemma integrable_of_mem_finRange_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) {n : ℕ} (b : Fin n → ℝ)
    (hZ_range : ∀ᵐ ω ∂P, Z ω ∈ Set.range b) : Integrable Z P := by
  let C : ℝ := ∑ j : Fin n, |b j|
  refine Integrable.of_bound hZ.aestronglyMeasurable C ?_
  filter_upwards [hZ_range] with ω ⟨j, hj⟩
  rw [← hj, Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j : Fin n ↦ |b j|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)

private lemma memLp_two_of_mem_finRange_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z) {n : ℕ} (b : Fin n → ℝ)
    (hZ_range : ∀ᵐ ω ∂P, Z ω ∈ Set.range b) : MemLp Z 2 P := by
  let C : ℝ := ∑ j : Fin n, |b j|
  refine MemLp.of_bound hZ.aestronglyMeasurable C ?_
  filter_upwards [hZ_range] with ω ⟨j, hj⟩
  rw [← hj, Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j : Fin n ↦ |b j|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)

private lemma integrable_mul_of_mem_finRange_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : Measurable X) (hY_int : Integrable Y P) {n : ℕ} (a : Fin n → ℝ)
    (hX_range : ∀ᵐ ω ∂P, X ω ∈ Set.range a) : Integrable (X * Y) P := by
  let C : ℝ := ∑ i : Fin n, |a i|
  refine hY_int.bdd_mul (c := C) hX.aestronglyMeasurable ?_
  filter_upwards [hX_range] with ω ⟨i, hi⟩
  rw [← hi, Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun i : Fin n ↦ |a i|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

private lemma exists_preimage_Iic_ae_eq_of_mem_finRange_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {k : ℕ} (c : Fin k → ℝ) (hc : StrictMono c)
    (hZ_range : ∀ᵐ ω ∂P, Z ω ∈ Set.range c) {u : ℝ} (hpos : P (Z ⁻¹' Set.Iic u) ≠ 0) :
    ∃ idx : Fin k, Z ⁻¹' Set.Iic u =ᵐ[P] Z ⁻¹' Set.Iic (c idx) := by
  let S : Finset (Fin k) := Finset.univ.filter fun idx ↦ c idx ≤ u
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub : Z ⁻¹' Set.Iic u ⊆ {ω | Z ω ∉ Set.range c} := by
      rintro ω (hω : Z ω ≤ u) ⟨idx, hidx⟩
      have hmem : idx ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hidx.trans_le hω⟩
      simp [hemp] at hmem
    exact hpos (measure_mono_null hsub (ae_iff.mp hZ_range))
  refine ⟨S.max' hS_ne, hZ_range.mono fun ω ⟨idx, hidx⟩ ↦ ?_⟩
  change Z ω ≤ u ↔ Z ω ≤ c (S.max' hS_ne)
  exact ⟨fun hu ↦ hidx.symm.trans_le (hc.monotone (S.le_max' idx
    (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hidx.trans_le hu⟩))),
    fun hc0 ↦ hc0.trans (Finset.mem_filter.mp (S.max'_mem hS_ne)).2⟩

/-- Finite-support random variables `X ∈ {a₀, ..., aₙ₋₁}` and `Y ∈ {b₀, ..., bₘ₋₁}` are
independent if and only if `E[XY | X ≤ a i, Y ≤ b j] = E[X | X ≤ a i, Y ≤ b j] *
E[Y | X ≤ a i, Y ≤ b j]` on every positive-probability grid quadrant. -/
theorem indepFun_iff_condExp_mul_Iic_grid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) {n m : ℕ}
    (a : Fin n → ℝ) (ha : StrictMono a) (b : Fin m → ℝ) (hb : StrictMono b)
    (hX_range : ∀ᵐ ω ∂P, X ω ∈ Set.range a) (hY_range : ∀ᵐ ω ∂P, Y ω ∈ Set.range b) :
    X ⟂ᵢ[P] Y ↔
      ∀ (i : Fin n) (j : Fin m), P (rectEvent X Y (Set.Iic (a i)) (Set.Iic (b j))) ≠ 0 →
        (P[|rectEvent X Y (Set.Iic (a i)) (Set.Iic (b j))])[X * Y] =
          (P[|rectEvent X Y (Set.Iic (a i)) (Set.Iic (b j))])[X] *
            (P[|rectEvent X Y (Set.Iic (a i)) (Set.Iic (b j))])[Y] := by
  rw [indepFun_iff_condExp_mul_rectEvent_Iic hX hY
    (integrable_of_mem_finRange_ae hX a hX_range) (integrable_of_mem_finRange_ae hY b hY_range)]
  refine ⟨fun h i j hpos ↦ h (a i) (b j) hpos, fun h s t hpos ↦ ?_⟩
  have hposX : P (X ⁻¹' Set.Iic s) ≠ 0 := fun h0 ↦
    hpos (measure_mono_null (by rw [rectEvent_def]; exact Set.inter_subset_left) h0)
  have hposY : P (Y ⁻¹' Set.Iic t) ≠ 0 := fun h0 ↦
    hpos (measure_mono_null (by rw [rectEvent_def]; exact Set.inter_subset_right) h0)
  obtain ⟨i₀, hi₀⟩ := exists_preimage_Iic_ae_eq_of_mem_finRange_ae a ha hX_range hposX
  obtain ⟨j₀, hj₀⟩ := exists_preimage_Iic_ae_eq_of_mem_finRange_ae b hb hY_range hposY
  have hae : rectEvent X Y (Set.Iic s) (Set.Iic t) =ᵐ[P]
      rectEvent X Y (Set.Iic (a i₀)) (Set.Iic (b j₀)) := by
    rw [rectEvent_def, rectEvent_def]
    exact EventuallyEqSet.inter hi₀ hj₀
  rw [cond_congr_ae hae]
  exact h i₀ j₀ (by rwa [← measure_congr hae])

/-- If `a₀ ≤ X` `P`-almost everywhere, then conditional uncorrelation holds automatically on
`rectEvent X Y (Set.Iic a₀) B` for every measurable `B`. -/
theorem condExp_mul_Iic_eq_of_le_min_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) {a₀ : ℝ}
    (hX_ge : ∀ᵐ ω ∂P, a₀ ≤ X ω) {B : Set ℝ} (hB : MeasurableSet B) :
    (P[|rectEvent X Y (Set.Iic a₀) B])[X * Y] =
      (P[|rectEvent X Y (Set.Iic a₀) B])[X] * (P[|rectEvent X Y (Set.Iic a₀) B])[Y] := by
  set U := rectEvent X Y (Set.Iic a₀) B
  rcases eq_or_ne (P U) 0 with h0 | hpos
  · simp [cond_eq_zero_of_meas_eq_zero h0]
  · have _ := cond_isProbabilityMeasure hpos
    have hae : X =ᵐ[P[|U]] fun _ ↦ a₀ := by
      filter_upwards [cond_absolutelyContinuous hX_ge,
        ae_cond_mem (measurableSet_rectEvent hX hY measurableSet_Iic hB)] with ω hge hmem
      rw [mem_rectEvent_iff] at hmem; exact le_antisymm hmem.1 hge
    have hmul : (P[|U])[X * Y] = (P[|U])[fun ω ↦ a₀ * Y ω] :=
      integral_congr_ae (hae.mono fun ω hω ↦ by dsimp only [Pi.mul_apply]; rw [hω])
    rw [hmul, integral_const_mul, integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- If `b₀ ≤ Y` `P`-almost everywhere, then conditional uncorrelation holds automatically on
`rectEvent X Y A (Set.Iic b₀)` for every measurable `A`. -/
theorem condExp_mul_Iic_eq_of_le_min_right {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) {b₀ : ℝ}
    (hY_ge : ∀ᵐ ω ∂P, b₀ ≤ Y ω) {A : Set ℝ} (hA : MeasurableSet A) :
    (P[|rectEvent X Y A (Set.Iic b₀)])[X * Y] =
      (P[|rectEvent X Y A (Set.Iic b₀)])[X] * (P[|rectEvent X Y A (Set.Iic b₀)])[Y] := by
  rw [rectEvent_comm, mul_comm X Y, condExp_mul_Iic_eq_of_le_min_left hY hX hY_ge hA, mul_comm]

private lemma twoPoint_mem_min_max_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    {x₁ x₂ : ℝ} (hZ : ∀ᵐ ω ∂P, Z ω = x₁ ∨ Z ω = x₂) :
    (∀ᵐ ω ∂P, Z ω ∈ Set.range ![min x₁ x₂, max x₁ x₂]) ∧
      (∀ᵐ ω ∂P, min x₁ x₂ ≤ Z ω) ∧ (∀ᵐ ω ∂P, Z ω ≤ max x₁ x₂) := by
  refine ⟨hZ.mono fun ω h ↦ ?_, hZ.mono fun _ h ↦ ?_, hZ.mono fun _ h ↦ ?_⟩
  · rcases le_total x₁ x₂ with hle | hle
    · rcases h with h1 | h2
      · exact ⟨0, by simp [min_eq_left hle, h1]⟩
      · exact ⟨1, by simp [max_eq_right hle, h2]⟩
    · rcases h with h1 | h2
      · exact ⟨1, by simp [max_eq_left hle, h1]⟩
      · exact ⟨0, by simp [min_eq_right hle, h2]⟩
  · rcases h with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  · rcases h with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _

/-- Two-point discrete random variables `X ∈ {a₁, a₂}` and `Y ∈ {b₁, b₂}` (`a₁ ≠ a₂`, `b₁ ≠ b₂`)
are independent if and only if `E[X * Y] = E[X] * E[Y]`. -/
theorem indepFun_iff_integral_mul_eq_of_twoPoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (hX_range : ∀ᵐ ω ∂P, X ω = a₁ ∨ X ω = a₂) (hY_range : ∀ᵐ ω ∂P, Y ω = b₁ ∨ Y ω = b₂) :
    X ⟂ᵢ[P] Y ↔ P[X * Y] = P[X] * P[Y] := by
  refine ⟨fun hXY ↦ hXY.integral_mul_eq_mul_integral hX.aestronglyMeasurable
    hY.aestronglyMeasurable, fun hmul ↦ ?_⟩
  let a := ![min a₁ a₂, max a₁ a₂]; let b := ![min b₁ b₂, max b₁ b₂]
  have ha_mono : StrictMono a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [a, min_lt_max.mpr ha]
  have hb_mono : StrictMono b := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [b, min_lt_max.mpr hb]
  obtain ⟨hX_mem, hX_ge, hX_le⟩ := twoPoint_mem_min_max_range hX_range
  obtain ⟨hY_mem, hY_ge, hY_le⟩ := twoPoint_mem_min_max_range hY_range
  rw [indepFun_iff_condExp_mul_Iic_grid hX hY a ha_mono b hb_mono hX_mem hY_mem]
  intro i j _; fin_cases i
  · exact condExp_mul_Iic_eq_of_le_min_left hX hY hX_ge measurableSet_Iic
  · fin_cases j
    · exact condExp_mul_Iic_eq_of_le_min_right hX hY hY_ge measurableSet_Iic
    · have hae : rectEvent X Y (Set.Iic (a 1)) (Set.Iic (b 1)) =ᵐ[P] Set.univ := by
        filter_upwards [hX_le, hY_le] with ω hx hy
        rw [mem_rectEvent_iff]
        exact ⟨fun _ ↦ mem_univ ω, fun _ ↦ ⟨hx, hy⟩⟩
      change (P[|rectEvent X Y (Set.Iic (a 1)) (Set.Iic (b 1))])[X * Y] =
        (P[|rectEvent X Y (Set.Iic (a 1)) (Set.Iic (b 1))])[X] *
          (P[|rectEvent X Y (Set.Iic (a 1)) (Set.Iic (b 1))])[Y]
      simpa [cond_congr_ae hae] using hmul

/-- For two-point discrete random variables `X ∈ {a₁, a₂}` and `Y ∈ {b₁, b₂}` (`a₁ ≠ a₂`,
`b₁ ≠ b₂`), `X ⟂ᵢ[P] Y ↔ cov[X, Y; P] = 0`. -/
theorem indepFun_iff_covariance_eq_zero_of_twoPoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (hX_range : ∀ᵐ ω ∂P, X ω = a₁ ∨ X ω = a₂) (hY_range : ∀ᵐ ω ∂P, Y ω = b₁ ∨ Y ω = b₂) :
    X ⟂ᵢ[P] Y ↔ cov[X, Y; P] = 0 := by
  have hX_mem : ∀ᵐ ω ∂P, X ω ∈ Set.range ![a₁, a₂] := hX_range.mono fun _ h ↦
    h.elim (fun h1 ↦ ⟨0, by simp [h1]⟩) fun h2 ↦ ⟨1, by simp [h2]⟩
  have hY_mem : ∀ᵐ ω ∂P, Y ω ∈ Set.range ![b₁, b₂] := hY_range.mono fun _ h ↦
    h.elim (fun h1 ↦ ⟨0, by simp [h1]⟩) fun h2 ↦ ⟨1, by simp [h2]⟩
  have hX_int := integrable_of_mem_finRange_ae hX ![a₁, a₂] hX_mem
  have hY_int := integrable_of_mem_finRange_ae hY ![b₁, b₂] hY_mem
  rw [indepFun_iff_integral_mul_eq_of_twoPoint hX hY ha hb hX_range hY_range,
    covariance_eq_sub_of_integrable hX_int hY_int
      (integrable_mul_of_mem_finRange_ae hX hY_int ![a₁, a₂] hX_mem), sub_eq_zero]

/-- For `{0, 1}`-valued random variables `X` and `Y`, `E[X * Y] = E[X] * E[Y]` and `X ⟂ᵢ[P] Y`
are both equivalent to `P.real (X ⁻¹' {1} ∩ Y ⁻¹' {1}) = P.real (X ⁻¹' {1}) * P.real (Y ⁻¹' {1})`.
-/
theorem indepFun_iff_probReal_inter_eq_mul_of_zero_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX_01 : ∀ᵐ ω ∂P, X ω = 0 ∨ X ω = 1) (hY_01 : ∀ᵐ ω ∂P, Y ω = 0 ∨ Y ω = 1) :
    (P[X * Y] = P[X] * P[Y] ↔
        P.real (X ⁻¹' {1} ∩ Y ⁻¹' {1}) = P.real (X ⁻¹' {1}) * P.real (Y ⁻¹' {1})) ∧
      (X ⟂ᵢ[P] Y ↔
        P.real (X ⁻¹' {1} ∩ Y ⁻¹' {1}) = P.real (X ⁻¹' {1}) * P.real (Y ⁻¹' {1})) := by
  have hX_ind : X =ᵐ[P] (X ⁻¹' {1}).indicator 1 := hX_01.mono fun _ h ↦ by
    rcases h with h0 | h1
    · simp [h0]
    · simp [h1]
  have hY_ind : Y =ᵐ[P] (Y ⁻¹' {1}).indicator 1 := hY_01.mono fun _ h ↦ by
    rcases h with h0 | h1
    · simp [h0]
    · simp [h1]
  have hXY_ind : X * Y =ᵐ[P] (X ⁻¹' {1} ∩ Y ⁻¹' {1}).indicator 1 := by
    filter_upwards [hX_01, hY_01] with ω hx hy
    rcases hx with h0 | h1 <;> rcases hy with k0 | k1
    · simp [h0, k0]
    · simp [h0, k1]
    · simp [h1, k0]
    · simp [h1, k1]
  have hEX : P[X] = P.real (X ⁻¹' {1}) := by
    rw [integral_congr_ae hX_ind, integral_indicator_one (hX (measurableSet_singleton 1))]
  have hEY : P[Y] = P.real (Y ⁻¹' {1}) := by
    rw [integral_congr_ae hY_ind, integral_indicator_one (hY (measurableSet_singleton 1))]
  have hEXY : P[X * Y] = P.real (X ⁻¹' {1} ∩ Y ⁻¹' {1}) := by
    rw [integral_congr_ae hXY_ind, integral_indicator_one
      ((hX (measurableSet_singleton 1)).inter (hY (measurableSet_singleton 1)))]
  have hequiv : P[X * Y] = P[X] * P[Y] ↔
      P.real (X ⁻¹' {1} ∩ Y ⁻¹' {1}) = P.real (X ⁻¹' {1}) * P.real (Y ⁻¹' {1}) := by
    rw [hEXY, hEX, hEY]
  exact ⟨hequiv, (indepFun_iff_integral_mul_eq_of_twoPoint hX hY zero_ne_one zero_ne_one
    hX_01 hY_01).trans hequiv⟩

/-- If `X ∈ S₁` and `Y ∈ S₂` almost surely for finite sets `S₁ S₂ : Finset ℝ`, then independence
is invariant under post-composition by any measurable maps `φ₁, φ₂ : ℝ → ℝ` that are injective on
`S₁` and `S₂`. -/
theorem indepFun_comp_injOn_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
    {S₁ S₂ : Finset ℝ} (hX_mem : ∀ᵐ ω ∂P, X ω ∈ (S₁ : Set ℝ))
    (hY_mem : ∀ᵐ ω ∂P, Y ω ∈ (S₂ : Set ℝ)) {φ₁ φ₂ : ℝ → ℝ} (hφ₁_meas : Measurable φ₁)
    (hφ₂_meas : Measurable φ₂) (hφ₁ : Set.InjOn φ₁ (S₁ : Set ℝ))
    (hφ₂ : Set.InjOn φ₂ (S₂ : Set ℝ)) :
    (φ₁ ∘ X) ⟂ᵢ[P] (φ₂ ∘ Y) ↔ X ⟂ᵢ[P] Y := by
  classical
  refine ⟨fun hcomp ↦ ?_, fun hXY ↦ hXY.comp hφ₁_meas hφ₂_meas⟩
  let invOn (S : Finset ℝ) (φ : ℝ → ℝ) : ℝ → ℝ := fun y ↦ ∑ x ∈ S, if y = φ x then x else 0
  have hmeas : ∀ S φ, Measurable (invOn S φ) := fun S φ ↦ Finset.measurable_sum _ fun x _ ↦
    Measurable.ite (measurableSet_singleton (φ x)) measurable_const measurable_const
  have hae : ∀ (Z : Ω → ℝ) (S : Finset ℝ) (φ : ℝ → ℝ),
      (∀ᵐ ω ∂P, Z ω ∈ (S : Set ℝ)) → Set.InjOn φ S → invOn S φ ∘ (φ ∘ Z) =ᵐ[P] Z :=
    fun Z S φ hZ hφ ↦ hZ.mono fun ω hω ↦ by
      change (∑ x ∈ S, if φ (Z ω) = φ x then x else 0) = Z ω
      rw [Finset.sum_eq_single (Z ω)
        (fun x hx hne ↦ ite_eq_right_iff.mpr fun h ↦ (hne (hφ hx hω h.symm)).elim)
        (fun hnot ↦ (hnot hω).elim), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  exact (hcomp.comp (hmeas S₁ φ₁) (hmeas S₂ φ₂)).congr
    (hae X S₁ φ₁ hX_mem hφ₁) (hae Y S₂ φ₂ hY_mem hφ₂)

/-- For two-point random variables `X ∈ {a₁, a₂}` and `Y ∈ {b₁, b₂}` (`a₁ ≠ a₂`, `b₁ ≠ b₂`), any
re-coding `φ₁, φ₂ : ℝ → ℝ` with `φ₁ a₁ ≠ φ₁ a₂` and `φ₂ b₁ ≠ φ₂ b₂` preserves `|pearsonCorr X Y P|`.
-/
theorem abs_pearsonCorr_comp_twoPoint_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (hX_range : ∀ᵐ ω ∂P, X ω = a₁ ∨ X ω = a₂) (hY_range : ∀ᵐ ω ∂P, Y ω = b₁ ∨ Y ω = b₂)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : φ₁ a₁ ≠ φ₁ a₂) (hφ₂ : φ₂ b₁ ≠ φ₂ b₂) :
    |pearsonCorr (φ₁ ∘ X) (φ₂ ∘ Y) P| = |pearsonCorr X Y P| := by
  let c₁ := (φ₁ a₂ - φ₁ a₁) / (a₂ - a₁); let d₁ := φ₁ a₁ - c₁ * a₁
  let c₂ := (φ₂ b₂ - φ₂ b₁) / (b₂ - b₁); let d₂ := φ₂ b₁ - c₂ * b₁
  have hc₁ : c₁ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hφ₁.symm) (sub_ne_zero.mpr ha.symm)
  have hc₂ : c₂ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hφ₂.symm) (sub_ne_zero.mpr hb.symm)
  have haff : ∀ {Z : Ω → ℝ} {x₁ x₂ : ℝ} {φ : ℝ → ℝ}, x₁ ≠ x₂ →
      (∀ᵐ ω ∂P, Z ω = x₁ ∨ Z ω = x₂) →
      φ ∘ Z =ᵐ[P] fun ω ↦ ((φ x₂ - φ x₁) / (x₂ - x₁)) * Z ω +
        (φ x₁ - ((φ x₂ - φ x₁) / (x₂ - x₁)) * x₁) := fun hx hZ ↦
    hZ.mono fun ω h ↦ by
      rcases h with rfl | rfl
      · simp
      · simp only [Function.comp_apply]; field_simp [sub_ne_zero.mpr hx.symm]; ring
  have hX_Lp : MemLp X 2 P := memLp_two_of_mem_finRange_ae hX ![a₁, a₂]
    (hX_range.mono fun _ h ↦ h.elim (fun h1 ↦ ⟨0, h1.symm⟩) fun h2 ↦ ⟨1, h2.symm⟩)
  have hY_Lp : MemLp Y 2 P := memLp_two_of_mem_finRange_ae hY ![b₁, b₂]
    (hY_range.mono fun _ h ↦ h.elim (fun h1 ↦ ⟨0, h1.symm⟩) fun h2 ↦ ⟨1, h2.symm⟩)
  rw [pearsonCorr_congr (haff ha hX_range) (haff hb hY_range),
    pearsonCorr_affine hX_Lp hY_Lp hc₁ hc₂ d₁ d₂, abs_mul]
  rcases lt_or_gt_of_ne (mul_ne_zero hc₁ hc₂) with hn | hp
  · rw [Real.sign_of_neg hn, abs_neg, abs_one, one_mul]
  · rw [Real.sign_of_pos hp, abs_one, one_mul]

end DiscreteGridAndTwoPoint

/-! ### 3. Local Small-Rectangle Uncorrelation for Finite-Support Variables -/

section LocalSmallRectangleFailure

/-- If `X` is supported on a finite set `S : Finset ℝ` and `Y` is an arbitrary measurable real
random variable (with zero moment hypotheses on `Y`), then below the minimum inter-atom gap
`ε > 0`, every positive-probability rectangle `[a, b] × [c, d]` of diameter `< ε` collapses `X`
to a single atom `x₀ ∈ S` and forces conditional covariance to vanish identically. -/
theorem exists_scale_condRectCov_eq_zero_of_finiteRange_left {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (S : Finset ℝ) (hX_mem : ∀ᵐ ω ∂P, X ω ∈ (S : Set ℝ)) :
    ∃ ε > 0, ∀ a b c d : ℝ, a ≤ b → c ≤ d → max (b - a) (d - c) < ε →
      P (rectEvent X Y (Set.Icc a b) (Set.Icc c d)) ≠ 0 →
      (∃ x₀ ∈ S, P (X ⁻¹' Set.Icc a b) = P (X ⁻¹' {x₀}) ∧
        X =ᵐ[P[|rectEvent X Y (Set.Icc a b) (Set.Icc c d)]] fun _ ↦ x₀) ∧
      (P[|rectEvent X Y (Set.Icc a b) (Set.Icc c d)])[X * Y] =
        (P[|rectEvent X Y (Set.Icc a b) (Set.Icc c d)])[X] *
          (P[|rectEvent X Y (Set.Icc a b) (Set.Icc c d)])[Y] ∧
      condRectCov X Y (Set.Icc a b) (Set.Icc c d) P = 0 := by
  let gaps : Finset ℝ := S.offDiag.image (fun p ↦ |p.1 - p.2|)
  let ε : ℝ := if h : gaps.Nonempty then gaps.min' h else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]; split_ifs with hg
    · obtain ⟨p, hp, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem gaps hg)
      rw [← hmin]; exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2)
    · exact zero_lt_one
  refine ⟨ε, hε_pos, fun a b c d _ _ hmax hpos ↦ ?_⟩
  have hba : b - a < ε := (le_max_left _ _).trans_lt hmax
  have hunique : ∀ x₀ ∈ S, ∀ x₁ ∈ S, x₀ ∈ Set.Icc a b → x₁ ∈ Set.Icc a b → x₀ = x₁ := by
    intro x₀ hx₀ x₁ hx₁ hx₀_ab hx₁_ab; by_contra hne
    have hmem : |x₀ - x₁| ∈ gaps :=
      Finset.mem_image.mpr ⟨(x₀, x₁), Finset.mem_offDiag.mpr ⟨hx₀, hx₁, hne⟩, rfl⟩
    have hε_le : ε ≤ |x₀ - x₁| := by
      have hg : gaps.Nonempty := ⟨_, hmem⟩
      dsimp only [ε]; split_ifs; exact Finset.min'_le gaps _ hmem
    have h1 : x₀ - x₁ ≤ b - a := by linarith [hx₀_ab.2, hx₁_ab.1]
    have h2 : -(b - a) ≤ x₀ - x₁ := by linarith [hx₀_ab.1, hx₁_ab.2]
    linarith [abs_le.mpr ⟨h2, h1⟩]
  have hne_inter : ∃ ω, X ω ∈ Set.Icc a b ∧ X ω ∈ (S : Set ℝ) := by
    by_contra hemp; push Not at hemp
    exact hpos <| measure_mono_null (fun ω hω ↦ by rw [mem_rectEvent_iff] at hω; exact hemp ω hω.1)
      (ae_iff.mp hX_mem)
  obtain ⟨ω₀, hω₀_ab, hω₀_S⟩ := hne_inter
  set x₀ : ℝ := X ω₀; set U : Set Ω := rectEvent X Y (Set.Icc a b) (Set.Icc c d)
  have _ := cond_isProbabilityMeasure hpos
  have hP_eq : P (X ⁻¹' Set.Icc a b) = P (X ⁻¹' {x₀}) :=
    measure_congr <| hX_mem.mono fun ω hω_S ↦ by
      change X ω ∈ Set.Icc a b ↔ X ω = x₀
      exact ⟨fun hx ↦ hunique (X ω) hω_S x₀ hω₀_S hx hω₀_ab, fun h ↦ h ▸ hω₀_ab⟩
  have hX_ae : X =ᵐ[P[|U]] fun _ ↦ x₀ := by
    filter_upwards [cond_absolutelyContinuous hX_mem,
      ae_cond_mem (measurableSet_rectEvent hX hY measurableSet_Icc measurableSet_Icc)]
      with ω hω_S hmem
    rw [mem_rectEvent_iff] at hmem; exact hunique (X ω) hω_S x₀ hω₀_S hmem.1 hω₀_ab
  have hmean_mul : (P[|U])[X * Y] = (P[|U])[X] * (P[|U])[Y] := by
    have hmul : (P[|U])[X * Y] = (P[|U])[fun ω ↦ x₀ * Y ω] :=
      integral_congr_ae (hX_ae.mono fun ω hω ↦ by dsimp only [Pi.mul_apply]; rw [hω])
    rw [hmul, integral_const_mul, integral_congr_ae hX_ae, integral_const, probReal_univ, one_smul]
  exact ⟨⟨x₀, hω₀_S, hP_eq, hX_ae⟩, hmean_mul,
    by rw [condRectCov_eq_sub_of_subset_Icc hX hY Subset.rfl Subset.rfl P, hmean_mul, sub_self]⟩

/-- Dependent locally uncorrelated finite-support witness: on `(Bool, fairBoolMeasure)`,
`X = Y = rademacherBool` are dependent (`¬ (X ⟂ᵢ[P] Y)`), yet for every small rectangle
`[a, b] × [c, d]` of diameter `< 1` (`ε = 1`), `condRectCov X Y [a, b] [c, d] P = 0`. -/
theorem exists_dependent_finiteRange_locallyUncorrelated_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : Ω → ℝ) (S : Finset ℝ),
      IsProbabilityMeasure P ∧ Measurable X ∧ Measurable Y ∧
      (∀ᵐ ω ∂P, X ω ∈ (S : Set ℝ)) ∧ ¬ (X ⟂ᵢ[P] Y) ∧
      ∃ ε > 0, ∀ a b c d : ℝ, a ≤ b → c ≤ d → max (b - a) (d - c) < ε →
        P (rectEvent X Y (Set.Icc a b) (Set.Icc c d)) ≠ 0 →
        (P[|rectEvent X Y (Set.Icc a b) (Set.Icc c d)])[X * Y] =
          (P[|rectEvent X Y (Set.Icc a b) (Set.Icc c d)])[X] *
            (P[|rectEvent X Y (Set.Icc a b) (Set.Icc c d)])[Y] ∧
        condRectCov X Y (Set.Icc a b) (Set.Icc c d) P = 0 := by
  let S : Finset ℝ := {-1, 1}; have hX : Measurable rademacherBool := Measurable.of_discrete
  have hmem : ∀ᵐ b ∂fairBoolMeasure, rademacherBool b ∈ (S : Set ℝ) :=
    .of_forall fun b ↦ by cases b <;> simp [S]
  have hnot : ¬ (rademacherBool ⟂ᵢ[fairBoolMeasure] rademacherBool) := fun hind ↦ by
    have hcov := hind.covariance_eq_zero memLp_rademacherBool memLp_rademacherBool
    rw [covariance_self Measurable.of_discrete.aemeasurable, variance_rademacherBool] at hcov
    norm_num at hcov
  obtain ⟨ε, hε_pos, hε⟩ :=
    exists_scale_condRectCov_eq_zero_of_finiteRange_left (P := fairBoolMeasure) hX hX S hmem
  exact ⟨Bool, inferInstance, fairBoolMeasure, rademacherBool, rademacherBool, S, inferInstance,
    hX, hX, hmem, hnot, ε, hε_pos,
    fun a b c d hab hcd hmax hpos ↦ (hε a b c d hab hcd hmax hpos).2⟩

end LocalSmallRectangleFailure

end Papers.arxiv_2406_01849

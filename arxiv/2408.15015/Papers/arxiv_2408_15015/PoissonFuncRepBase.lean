module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Alternating Minimization Schemes for Computing Rate-Distortion-Perception
   Functions With f -Divergence Perception Constraints", arXiv:2408.15015v1,
   https://arxiv.org/abs/2408.15015v1, DOI: https://doi.org/10.1109/tit.2025.3604602. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15015.CommonRandQuantile

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Poisson Functional Representation Encoder, Decoder, and Mecke Identities

Constructs the finite-alphabet Poisson Functional Representation (PFR) encoder `pfrEncode` and
decoder `pfrDecode` on top of the marked Poisson point process `markedPFRPP r` derived from
`fullPFRPP` and `quantilePMF r`, and proves the slice-finiteness, measurability, uniqueness,
and Mecke marginal identities (`lintegral_minInd_eq`) used for the distribution and expected
code-length bounds.

## Main declarations
* `pfrWeight`, `pfrHasWeight`, `leSet`, `isSliceFinite`, `isUniqueMin`, `pfrGLog`.
* `markedIntensity`, `markedPFRPP`, `isPoissonRandomMeasure_markedPFRPP`.
* `pfrEncode`, `pfrDecode`, `pfrEncode_pos`, `measurable_pfrEncode`, `measurable_pfrDecode`.
* `pfrEncode_bound_of_isUniqueMin`, `minInd`, `lintegral_minInd_eq`.

## Source correspondence (`main.tex`)
* `\label{subsec:literature_review}` (`line 107`) & Section II-A (`lines 141–197`):
  marked Poisson point process construction and Mecke marginal calculations for PFR. -/

public section
noncomputable section

namespace Papers.arxiv_2408_15015

open Filter Function MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Marked Point Process Predicates and Intensity -/

section PFRBase
variable {A : Type*}

/-- Radon–Nikodym weight `q(a) / r(a)` for the PFR thinning/reweighting order. -/
def pfrWeight (r q : PMF A) (a : A) : ℝ := (q a).toReal / (r a).toReal

theorem pfrWeight_def (r q : PMF A) (a : A) :
    pfrWeight r q a = (q a).toReal / (r a).toReal := by rfl

/-- Positivity predicate `q(a) ≠ 0 ∧ r(a) ≠ 0` ensuring strictly positive weight. -/
def pfrHasWeight (r q : PMF A) (a : A) : Prop := q a ≠ 0 ∧ r a ≠ 0

theorem pfrHasWeight_def (r q : PMF A) (a : A) :
    pfrHasWeight r q a ↔ q a ≠ 0 ∧ r a ≠ 0 := by rfl

theorem pfrWeight_pos {r q : PMF A} {a : A} (h : pfrHasWeight r q a) :
    0 < pfrWeight r q a :=
  div_pos (ENNReal.toReal_pos h.1 (q.apply_ne_top a)) (ENNReal.toReal_pos h.2 (r.apply_ne_top a))

theorem pfrWeight_nonneg (r q : PMF A) (a : A) : 0 ≤ pfrWeight r q a :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Points `(s, y')` strictly preceding `(t, y)` in normalized arrival time `s / w(y')`. -/
def strictBefore (r q : PMF A) (t : ℝ) (y : A) : Set (ℝ × A) :=
  {p | 0 < p.1 ∧ pfrHasWeight r q p.2 ∧ p.1 / pfrWeight r q p.2 < t / pfrWeight r q y}

theorem strictBefore_def (r q : PMF A) (t : ℝ) (y : A) : strictBefore r q t y =
    {p | 0 < p.1 ∧ pfrHasWeight r q p.2 ∧ p.1 / pfrWeight r q p.2 < t / pfrWeight r q y} := by
  rfl

/-- Points `(s, y')` tied with `(t, y)` in normalized arrival time `s / w(y')`. -/
def tieSet (r q : PMF A) (t : ℝ) (y : A) : Set (ℝ × A) :=
  {p | 0 < p.1 ∧ pfrHasWeight r q p.2 ∧ p.1 / pfrWeight r q p.2 = t / pfrWeight r q y}

theorem tieSet_def (r q : PMF A) (t : ℝ) (y : A) : tieSet r q t y =
    {p | 0 < p.1 ∧ pfrHasWeight r q p.2 ∧ p.1 / pfrWeight r q p.2 = t / pfrWeight r q y} := by
  rfl

/-- Points `(s, y')` at or before `(t, y)` in normalized arrival time `s / w(y')`. -/
def leSet (r q : PMF A) (t : ℝ) (y : A) : Set (ℝ × A) :=
  {p | 0 < p.1 ∧ pfrHasWeight r q p.2 ∧ p.1 / pfrWeight r q p.2 ≤ t / pfrWeight r q y}

theorem leSet_def (r q : PMF A) (t : ℝ) (y : A) : leSet r q t y =
    {p | 0 < p.1 ∧ pfrHasWeight r q p.2 ∧ p.1 / pfrWeight r q p.2 ≤ t / pfrWeight r q y} := by
  rfl

private lemma leSet_eq_union (r q : PMF A) (t : ℝ) (y : A) :
    leSet r q t y = strictBefore r q t y ∪ tieSet r q t y := by
  ext p; simp [leSet, strictBefore, tieSet, le_iff_lt_or_eq, and_or_left]

private lemma measurableSet_pfrRel [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    (r q : PMF A) {rel : ℝ → ℝ → Prop} (hrel : MeasurableSet {ab : ℝ × ℝ | rel ab.1 ab.2}) :
    MeasurableSet {z : (ℝ × A) × (ℝ × A) |
      0 < z.2.1 ∧ pfrHasWeight r q z.2.2 ∧
        rel (z.2.1 / pfrWeight r q z.2.2) (z.1.1 / pfrWeight r q z.1.2)} := by
  rw [show {z : (ℝ × A) × (ℝ × A) | 0 < z.2.1 ∧ pfrHasWeight r q z.2.2 ∧
        rel (z.2.1 / pfrWeight r q z.2.2) (z.1.1 / pfrWeight r q z.1.2)} =
      {z | 0 < z.2.1} ∩ ((fun z : (ℝ × A) × (ℝ × A) ↦ z.2.2) ⁻¹' {a | pfrHasWeight r q a}) ∩
        ((fun z : (ℝ × A) × (ℝ × A) ↦
          (z.2.1 / pfrWeight r q z.2.2, z.1.1 / pfrWeight r q z.1.2)) ⁻¹'
            {ab : ℝ × ℝ | rel ab.1 ab.2}) by ext z; simp [and_assoc]]
  have hr1 : Measurable fun p : ℝ × A ↦ p.1 / pfrWeight r q p.2 :=
    measurable_fst.div ((measurable_of_countable (pfrWeight r q)).comp measurable_snd)
  exact ((measurableSet_lt measurable_const measurable_snd.fst).inter
    ((MeasurableSet.of_discrete (s := {a : A | pfrHasWeight r q a})).preimage
      measurable_snd.snd)).inter (hrel.preimage ((hr1.comp measurable_snd).prodMk
        (hr1.comp measurable_fst)))

private lemma measurableSet_strictBefore [MeasurableSpace A] [Countable A]
    [MeasurableSingletonClass A] (r q : PMF A) (t : ℝ) (y : A) :
    MeasurableSet (strictBefore r q t y) :=
  (measurableSet_pfrRel r q (rel := (· < ·))
    (measurableSet_lt measurable_fst measurable_snd)).preimage
      ((measurable_const (a := (t, y))).prodMk measurable_id)

private lemma measurableSet_tieSet [MeasurableSpace A] [Countable A]
    [MeasurableSingletonClass A] (r q : PMF A) (t : ℝ) (y : A) :
    MeasurableSet (tieSet r q t y) :=
  (measurableSet_pfrRel r q (rel := (· = ·))
    (measurableSet_eq_fun measurable_fst measurable_snd)).preimage
      ((measurable_const (a := (t, y))).prodMk measurable_id)

theorem measurableSet_leSet [MeasurableSpace A] [Countable A]
    [MeasurableSingletonClass A] (r q : PMF A) (t : ℝ) (y : A) :
    MeasurableSet (leSet r q t y) := by
  rw [leSet_eq_union]
  exact (measurableSet_strictBefore r q t y).union (measurableSet_tieSet r q t y)

/-- Finiteness of a point measure on every unit time slice `(k, k + 1] × univ`. -/
def isSliceFinite [MeasurableSpace A] (ξ : Measure (ℝ × A)) : Prop :=
  ∀ k : ℕ, ξ (Set.Ioc (k : ℝ) ((k : ℝ) + 1) ×ˢ Set.univ) < ∞

theorem isSliceFinite_def [MeasurableSpace A] (ξ : Measure (ℝ × A)) :
    isSliceFinite ξ ↔ ∀ k : ℕ, ξ (Set.Ioc (k : ℝ) ((k : ℝ) + 1) ×ˢ Set.univ) < ∞ := by rfl

private lemma measurableSet_isSliceFinite [MeasurableSpace A] :
    MeasurableSet {ξ : Measure (ℝ × A) | isSliceFinite ξ} := by
  rw [show {ξ : Measure (ℝ × A) | isSliceFinite ξ} =
      ⋂ k : ℕ, {ξ : Measure (ℝ × A) | ξ (Set.Ioc (k : ℝ) ((k : ℝ) + 1) ×ˢ Set.univ) < ∞} by
    ext ξ; simp [isSliceFinite]]
  exact MeasurableSet.iInter fun k ↦ measurableSet_lt
    (Measure.measurable_coe (measurableSet_Ioc.prod MeasurableSet.univ)) measurable_const

theorem isSliceFinite_add_dirac [MeasurableSpace A] {ξ : Measure (ℝ × A)}
    (hξ : isSliceFinite ξ) (p : ℝ × A) : isSliceFinite (ξ + Measure.dirac p) := fun k ↦
  ENNReal.add_lt_top.mpr ⟨hξ k, measure_lt_top _ _⟩

private lemma measurable_sliceSum_set [MeasurableSpace A] {S : (ℝ × A) → Set (ℝ × A)}
    (hS_sub : ∀ p, S p ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ)
    (hS_meas : MeasurableSet {q : (ℝ × A) × (ℝ × A) | q.2 ∈ S q.1}) :
    Measurable fun q : (ℝ × A) × Measure (ℝ × A) ↦
      @ite ℝ≥0∞ (isSliceFinite q.2) (Classical.propDecidable _) (q.2 (S q.1)) 0 := by
  classical
  let B : ℕ → Set (ℝ × A) := fun k ↦ Set.Ioc (k : ℝ) ((k : ℝ) + 1) ×ˢ Set.univ
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦ measurableSet_Ioc.prod MeasurableSet.univ
  have hB_disj : Pairwise (Function.onFun Disjoint B) := fun k₁ k₂ hne ↦ Set.disjoint_left.mpr
    fun p hp₁ hp₂ ↦ Set.disjoint_left.mp (pairwise_disjoint_Ioc_nat hne) hp₁.1 hp₂.1
  have hB_union : (⋃ k : ℕ, B k) = Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set A) := by
    ext ⟨t, a⟩; simp only [B, Set.mem_iUnion, Set.mem_prod, Set.mem_univ, and_true]
    rw [← iUnion_Ioc_nat_eq_Ioi, Set.mem_iUnion]
  let g_ind : (ℝ × A) × (ℝ × A) × Measure (ℝ × A) → ℝ≥0∞ :=
    fun q ↦ {r : (ℝ × A) × (ℝ × A) | r.2 ∈ S r.1}.indicator 1 (q.1, q.2.1)
  have hg_meas : Measurable g_ind := (measurable_one.indicator hS_meas).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  let term : ℕ → (ℝ × A) × Measure (ℝ × A) → ℝ≥0∞ := fun k q ↦
    {q : (ℝ × A) × Measure (ℝ × A) | q.2 (B k) < ∞}.indicator
      (fun q ↦ ∫⁻ x in B k, g_ind (q.1, x, q.2) ∂q.2) q
  have hsum : (fun q : (ℝ × A) × Measure (ℝ × A) ↦
      @ite ℝ≥0∞ (isSliceFinite q.2) (Classical.propDecidable _) (q.2 (S q.1)) 0) =
      fun q ↦ if isSliceFinite q.2 then ∑' k : ℕ, term k q else 0 := by
    ext ⟨p, ξ⟩; dsimp only; split_ifs with hfin
    · have hS_p : MeasurableSet (S p) := hS_meas.preimage (measurable_const.prodMk measurable_id)
      have hdisj_p : Pairwise (Function.onFun Disjoint fun k : ℕ ↦ S p ∩ B k) :=
        fun k₁ k₂ hne ↦ (hB_disj hne).mono Set.inter_subset_right Set.inter_subset_right
      rw [show S p = ⋃ k : ℕ, S p ∩ B k by
        rw [← Set.inter_iUnion, hB_union, Set.inter_eq_left.mpr (hS_sub p)],
        measure_iUnion hdisj_p fun k ↦ hS_p.inter (hB_meas k)]
      refine tsum_congr fun k ↦ ?_; dsimp only [term]
      rw [Set.indicator_of_mem (hfin k), setLIntegral_congr_fun (hB_meas k)
          (f := fun x ↦ g_ind (p, x, ξ)) (g := (S p).indicator (fun _ ↦ (1 : ℝ≥0∞)))
          fun x _ ↦ by simp [g_ind, Set.indicator_apply],
        lintegral_indicator hS_p, setLIntegral_one, Measure.restrict_apply hS_p]
    · rfl
  rw [hsum]
  exact Measurable.ite (measurableSet_isSliceFinite.preimage measurable_snd)
    (Measurable.tsum fun k ↦
      Measure.measurable_indicator_lt_top_setLIntegral_param (hB_meas k) hg_meas)
    measurable_const

/-- Predicate asserting that `p` is the unique minimizer of `t / w(y)` in `ξ`. -/
def isUniqueMin [MeasurableSpace A] (r q : PMF A) (ξ : Measure (ℝ × A))
    (p : ℝ × A) : Prop :=
  0 < p.1 ∧ pfrHasWeight r q p.2 ∧ isSliceFinite ξ ∧
    ξ (strictBefore r q p.1 p.2) = 0 ∧ ξ (tieSet r q p.1 p.2) = 1

theorem isUniqueMin_def [MeasurableSpace A] (r q : PMF A) (ξ : Measure (ℝ × A))
    (p : ℝ × A) :
    isUniqueMin r q ξ p ↔
      0 < p.1 ∧ pfrHasWeight r q p.2 ∧ isSliceFinite ξ ∧
        ξ (strictBefore r q p.1 p.2) = 0 ∧ ξ (tieSet r q p.1 p.2) = 1 := by rfl

theorem isUniqueMin.hasWeight [MeasurableSpace A] {r q : PMF A} {ξ : Measure (ℝ × A)}
    {p : ℝ × A} (h : isUniqueMin r q ξ p) : pfrHasWeight r q p.2 := h.2.1

theorem measurableSet_isUniqueMin [MeasurableSpace A] [Countable A]
    [MeasurableSingletonClass A] (r q : PMF A) :
    MeasurableSet {q' : (ℝ × A) × Measure (ℝ × A) | isUniqueMin r q q'.2 q'.1} := by
  have hm1 := measurable_sliceSum_set (A := A) (S := fun p ↦ strictBefore r q p.1 p.2)
    (fun _ _ hp ↦ ⟨hp.1, Set.mem_univ _⟩)
    (measurableSet_pfrRel r q (rel := (· < ·)) (measurableSet_lt measurable_fst measurable_snd))
  have hm2 := measurable_sliceSum_set (A := A) (S := fun p ↦ tieSet r q p.1 p.2)
    (fun _ _ hp ↦ ⟨hp.1, Set.mem_univ _⟩)
    (measurableSet_pfrRel r q (rel := (· = ·))
      (measurableSet_eq_fun measurable_fst measurable_snd))
  rw [show {z : (ℝ × A) × Measure (ℝ × A) | isUniqueMin r q z.2 z.1} =
      {z | 0 < z.1.1} ∩ ((fun z : (ℝ × A) × Measure (ℝ × A) ↦ z.1.2) ⁻¹'
        {a : A | pfrHasWeight r q a}) ∩ {z | isSliceFinite z.2} ∩
        {z | (@ite ℝ≥0∞ (isSliceFinite z.2) (Classical.propDecidable _)
          (z.2 (strictBefore r q z.1.1 z.1.2)) 0) = (0 : ℝ≥0∞)} ∩
        {z | (@ite ℝ≥0∞ (isSliceFinite z.2) (Classical.propDecidable _)
          (z.2 (tieSet r q z.1.1 z.1.2)) 0) = (1 : ℝ≥0∞)} by
    ext ⟨p, ξ⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, isUniqueMin, and_assoc]
    exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦
        ⟨h1, h2, h3, by simpa [h3] using h4, by simpa [h3] using h5⟩,
      fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, by simpa [h3] using h4, by simpa [h3] using h5⟩⟩]
  exact ((((measurableSet_lt measurable_const measurable_fst.fst).inter
    ((MeasurableSet.of_discrete (s := {a : A | pfrHasWeight r q a})).preimage
      measurable_fst.snd)).inter
    (measurableSet_isSliceFinite.preimage measurable_snd)).inter
    (measurableSet_eq_fun hm1 measurable_const)).inter (measurableSet_eq_fun hm2 measurable_const)

/-- Mecke integrand upper-bounding `log K` at the unique minimizing point `(p, ξ)`. -/
def pfrGLog [MeasurableSpace A] (r q : PMF A) (z : (ℝ × A) × Measure (ℝ × A)) : ℝ≥0∞ :=
  {z : (ℝ × A) × Measure (ℝ × A) | isUniqueMin r q z.2 z.1}.indicator (fun z ↦
    ENNReal.ofReal (Real.log ((@ite ℝ≥0∞ (isSliceFinite z.2) (Classical.propDecidable _)
      (z.2 (Set.Ioc 0 (z.1.1 + 1) ×ˢ Set.univ)) 0).toReal))) z

theorem pfrGLog_def [MeasurableSpace A] (r q : PMF A) (z : (ℝ × A) × Measure (ℝ × A)) :
    pfrGLog r q z =
      {z : (ℝ × A) × Measure (ℝ × A) | isUniqueMin r q z.2 z.1}.indicator (fun z ↦
        ENNReal.ofReal (Real.log ((@ite ℝ≥0∞ (isSliceFinite z.2) (Classical.propDecidable _)
          (z.2 (Set.Ioc 0 (z.1.1 + 1) ×ˢ Set.univ)) 0).toReal))) z := by rfl

theorem measurable_pfrGLog [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    (r q : PMF A) : Measurable (pfrGLog r q) := by
  have hS_sub : ∀ p : ℝ × A, Set.Ioc (0 : ℝ) (p.1 + 1) ×ˢ (Set.univ : Set A) ⊆
      Set.Ioi (0 : ℝ) ×ˢ Set.univ := fun _ _ hp ↦ ⟨hp.1.1, Set.mem_univ _⟩
  have hS_meas : MeasurableSet
      {z : (ℝ × A) × (ℝ × A) | z.2 ∈ Set.Ioc (0 : ℝ) (z.1.1 + 1) ×ˢ (Set.univ : Set A)} := by
    rw [show {z : (ℝ × A) × (ℝ × A) |
        z.2 ∈ Set.Ioc (0 : ℝ) (z.1.1 + 1) ×ˢ (Set.univ : Set A)} =
        {z | 0 < z.2.1} ∩ {z | z.2.1 ≤ z.1.1 + 1} by ext z; simp [Set.mem_Ioc]]
    exact (measurableSet_lt measurable_const measurable_snd.fst).inter
      (measurableSet_le measurable_snd.fst (measurable_fst.fst.add measurable_const))
  exact (ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
    ((measurable_sliceSum_set hS_sub hS_meas).comp
      (measurable_fst.prodMk measurable_snd)).ennreal_toReal)).indicator
    (measurableSet_isUniqueMin r q)

/-- Marked Poisson intensity measure `Leb((0, ∞)) × r` on `ℝ × A`. -/
def markedIntensity [MeasurableSpace A] (r : PMF A) : Measure (ℝ × A) :=
  (volume.restrict (Set.Ioi (0 : ℝ))).prod r.toMeasure

theorem markedIntensity_def [MeasurableSpace A] (r : PMF A) :
    markedIntensity r = (volume.restrict (Set.Ioi (0 : ℝ))).prod r.toMeasure := by rfl

instance instSigmaFinite_markedIntensity [MeasurableSpace A] (r : PMF A) :
    SigmaFinite (markedIntensity r) := by dsimp [markedIntensity]; infer_instance

end PFRBase

/-! ### 2. Marked Poisson Point Process, Encoder, Decoder, and Mecke Identities -/

section PoissonFuncRepBase

variable {A : Type*} [Fintype A] [MeasurableSpace A] [Nonempty A]

/-- Marked Poisson point process on `ℝ × A` induced by pushing `fullPFRPP` via `quantilePMF r`. -/
def markedPFRPP (r : PMF A) (ω : PFROmega) : Measure (ℝ × A) :=
  (fullPFRPP ω).map (Prod.map id (quantilePMF r))

theorem markedPFRPP_def (r : PMF A) :
    markedPFRPP r = fun ω ↦ (fullPFRPP ω).map (Prod.map id (quantilePMF r)) := by rfl

theorem measurable_markedPFRPP (r : PMF A) : Measurable (markedPFRPP r) :=
  (Measure.measurable_map _ (measurable_id.prodMap (measurable_quantilePMF r))).comp
    measurable_fullPFRPP

theorem isPoissonRandomMeasure_markedPFRPP [MeasurableSingletonClass A] (r : PMF A) :
    IsPoissonRandomMeasure pfrOmegaMeasure (markedPFRPP r) (markedIntensity r) := by
  have hm := isPoissonRandomMeasure_fullPFRPP.map
    (measurable_id.prodMap (measurable_quantilePMF r))
  have hint : pfrBaseIntensity.map (Prod.map id (quantilePMF r)) = markedIntensity r := by
    rw [pfrBaseIntensity_def,
      ← Measure.map_prod_map (volume.restrict (Set.Ioi (0 : ℝ))) pfrBoxMeasure
        measurable_id (measurable_quantilePMF r),
      Measure.map_id, pfrBoxMeasure_def, map_volume_restrict_Ioc_quantilePMF r, markedIntensity]
  change IsPoissonRandomMeasure pfrOmegaMeasure
    (fun ω ↦ (fullPFRPP ω).map (Prod.map id (quantilePMF r))) (markedIntensity r)
  rwa [← hint]

/-- `(k, j)`-th point `(T, Y)` in the marked Poisson point process `markedPFRPP r ω`. -/
def pfrPt (r : PMF A) (ω : PFROmega) (k j : ℕ) : ℝ × A :=
  let p := normalizePFRPt k ((ω k).2 j); (p.1, quantilePMF r p.2)

omit [MeasurableSpace A] in
theorem pfrPt_def (r : PMF A) (ω : PFROmega) (k j : ℕ) :
    pfrPt r ω k j = let p := normalizePFRPt k ((ω k).2 j); (p.1, quantilePMF r p.2) := by rfl

private lemma measurable_pfrPt (r : PMF A) (k j : ℕ) :
    Measurable fun ω : PFROmega ↦ pfrPt r ω k j :=
  let h1 : Measurable fun ω : PFROmega ↦ normalizePFRPt k ((ω k).2 j) :=
    (measurable_normalizePFRPt k).comp
      ((measurable_pi_apply j).comp (measurable_snd.comp (measurable_pi_apply k)))
  h1.fst.prodMk ((measurable_quantilePMF r).comp h1.snd)

omit [MeasurableSpace A] in
theorem pfrPt_mem_Ioc (r : PMF A) (ω : PFROmega) (k j : ℕ) :
    (pfrPt r ω k j).1 ∈ Set.Ioc (k : ℝ) ((k : ℝ) + 1) :=
  (normalizePFRPt_mem_Ioc k ((ω k).2 j)).1

private lemma markedPFRPP_eq_sum_dirac (r : PMF A) (ω : PFROmega) :
    markedPFRPP r ω =
      Measure.sum fun k : ℕ ↦ ∑ j ∈ Finset.range (ω k).1, Measure.dirac (pfrPt r ω k j) := by
  ext s hs
  have hmap : Measurable (Prod.map (id : ℝ → ℝ) (quantilePMF r)) :=
    measurable_id.prodMap (measurable_quantilePMF r)
  rw [markedPFRPP, Measure.map_apply hmap hs, fullPFRPP_def, Measure.sum_apply _ (hmap hs),
    Measure.sum_apply _ hs]
  refine tsum_congr fun k ↦ ?_; simp only [slicePFRPP_def]
  rw [finset_sum_measure_apply, finset_sum_measure_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Measure.dirac_apply' _ (hmap hs), Measure.dirac_apply' _ hs]; rfl

theorem lintegral_markedPFRPP (r : PMF A) (ω : PFROmega) {f : ℝ × A → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ p, f p ∂(markedPFRPP r ω) = ∑' k : ℕ, ∑ j ∈ Finset.range (ω k).1, f (pfrPt r ω k j) := by
  rw [markedPFRPP_eq_sum_dirac, lintegral_sum_measure]
  refine tsum_congr fun k ↦ ?_; rw [lintegral_finset_sum_measure]
  exact Finset.sum_congr rfl fun j _ ↦ lintegral_dirac' _ hf

private lemma markedPFRPP_apply_eq_tsum (r : PMF A) (ω : PFROmega) {s : Set (ℝ × A)}
    (hs : MeasurableSet s) : markedPFRPP r ω s =
      ∑' k : ℕ, ∑ j ∈ Finset.range (ω k).1, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (pfrPt r ω k j) := by
  rw [markedPFRPP_eq_sum_dirac, Measure.sum_apply _ hs]
  refine tsum_congr fun k ↦ ?_; rw [finset_sum_measure_apply]
  exact Finset.sum_congr rfl fun j _ ↦ Measure.dirac_apply' _ hs

private lemma markedPFRPP_slice_lt_top (r : PMF A) (ω : PFROmega) (k : ℕ) :
    markedPFRPP r ω (Set.Ioc (k : ℝ) ((k : ℝ) + 1) ×ˢ Set.univ) < ∞ := by
  rw [markedPFRPP_apply_eq_tsum r ω (measurableSet_Ioc.prod MeasurableSet.univ), tsum_eq_single k
    (fun m hm ↦ Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (fun hmem ↦
      Set.disjoint_left.mp (pairwise_disjoint_Ioc_nat hm) (pfrPt_mem_Ioc r ω m j)
        (Set.mem_prod.mp hmem).1) _)]
  exact ENNReal.sum_lt_top.mpr fun j _ ↦ by rw [Set.indicator_apply]; split_ifs <;> simp

theorem isSliceFinite_markedPFRPP (r : PMF A) (ω : PFROmega) :
    isSliceFinite (markedPFRPP r ω) := fun k ↦ markedPFRPP_slice_lt_top r ω k

theorem markedPFRPP_Ioc_lt_top (r : PMF A) (ω : PFROmega) (T : ℝ) :
    markedPFRPP r ω (Set.Ioc (0 : ℝ) T ×ˢ Set.univ) < ∞ := by
  have hsub : Set.Ioc (0 : ℝ) T ×ˢ (Set.univ : Set A) ⊆
      ⋃ k ∈ Finset.range (⌈T⌉₊ + 1), Set.Ioc (k : ℝ) ((k : ℝ) + 1) ×ˢ (Set.univ : Set A) := by
    rintro ⟨t, a⟩ ⟨⟨ht0, htT⟩, _⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (iUnion_Ioc_nat_eq_Ioi.symm.subset ht0)
    exact Set.mem_biUnion (Finset.mem_range.mpr
      (Nat.lt_succ_of_lt (Nat.lt_ceil.mpr (lt_of_lt_of_le hk.1 htT)))) ⟨hk, Set.mem_univ _⟩
  exact lt_of_le_of_lt (measure_mono hsub) (lt_of_le_of_lt (measure_biUnion_finset_le _ _)
    (ENNReal.sum_lt_top.mpr fun k _ ↦ markedPFRPP_slice_lt_top r ω k))

private lemma one_le_markedPFRPP_of_mem (r : PMF A) (ω : PFROmega) {k j : ℕ} (hj : j < (ω k).1)
    {s : Set (ℝ × A)} (hs : MeasurableSet s) (hmem : pfrPt r ω k j ∈ s) :
    1 ≤ markedPFRPP r ω s := by
  rw [markedPFRPP_apply_eq_tsum r ω hs]
  refine le_trans ?_ (le_tsum _ k)
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_range.mpr hj))
  rw [Set.indicator_of_mem hmem]

private lemma two_le_markedPFRPP_of_mem (r : PMF A) (ω : PFROmega) {k₁ j₁ k₂ j₂ : ℕ}
    (hj₁ : j₁ < (ω k₁).1) (hj₂ : j₂ < (ω k₂).1) (hne : (k₁, j₁) ≠ (k₂, j₂))
    {s : Set (ℝ × A)} (hs : MeasurableSet s) (hm₁ : pfrPt r ω k₁ j₁ ∈ s)
    (hm₂ : pfrPt r ω k₂ j₂ ∈ s) : (2 : ℝ≥0∞) ≤ markedPFRPP r ω s := by
  rw [markedPFRPP_apply_eq_tsum r ω hs]
  have hpt : ∀ k j, j < (ω k).1 → pfrPt r ω k j ∈ s → (1 : ℝ≥0∞) ≤
      ∑ j' ∈ Finset.range (ω k).1, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (pfrPt r ω k j') :=
    fun k j hj hm ↦ le_trans (by rw [Set.indicator_of_mem hm])
      (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_range.mpr hj))
  by_cases hk : k₁ = k₂
  · subst hk; have hjne : j₁ ≠ j₂ := fun hj ↦ hne (congrArg (k₁, ·) hj)
    refine le_trans ?_ (le_tsum _ k₁)
    have hsub : ({j₁, j₂} : Finset ℕ) ⊆ Finset.range (ω k₁).1 := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_range.mpr hj₁
      · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_range.mpr hj₂
    have hs2 := Finset.sum_le_sum_of_subset (f := fun m ↦
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (pfrPt r ω k₁ m)) hsub
    rw [Finset.sum_pair hjne, Set.indicator_of_mem hm₁, Set.indicator_of_mem hm₂] at hs2
    exact le_trans (by norm_num) hs2
  · have hpair := sum_le_tsum ({k₁, k₂} : Finset ℕ) (f := fun m ↦
      ∑ j' ∈ Finset.range (ω m).1, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (pfrPt r ω m j'))
    rw [Finset.sum_pair hk] at hpair
    exact le_trans (by norm_num : (2 : ℝ≥0∞) ≤ 1 + 1)
      (le_trans (add_le_add (hpt k₁ j₁ hj₁ hm₁) (hpt k₂ j₂ hj₂ hm₂)) hpair)

private lemma atMostOne_isUniqueMin [MeasurableSingletonClass A] (r q : PMF A) (ω : PFROmega)
    {k₁ j₁ k₂ j₂ : ℕ} (hj₁ : j₁ < (ω k₁).1) (hj₂ : j₂ < (ω k₂).1)
    (hu₁ : isUniqueMin r q (markedPFRPP r ω) (pfrPt r ω k₁ j₁))
    (hu₂ : isUniqueMin r q (markedPFRPP r ω) (pfrPt r ω k₂ j₂)) : (k₁, j₁) = (k₂, j₂) := by
  by_contra hne; set p₁ := pfrPt r ω k₁ j₁; set p₂ := pfrPt r ω k₂ j₂
  rcases lt_trichotomy (p₁.1 / pfrWeight r q p₁.2) (p₂.1 / pfrWeight r q p₂.2) with
    hlt | heq | hgt
  · have h1 := one_le_markedPFRPP_of_mem r ω hj₁ (measurableSet_strictBefore r q p₂.1 p₂.2)
      ⟨hu₁.1, hu₁.2.1, hlt⟩; rw [hu₂.2.2.2.1] at h1; simp at h1
  · have h2 := two_le_markedPFRPP_of_mem r ω hj₁ hj₂ hne (measurableSet_tieSet r q p₁.1 p₁.2)
      ⟨hu₁.1, hu₁.2.1, rfl⟩ ⟨hu₂.1, hu₂.2.1, heq.symm⟩; rw [hu₁.2.2.2.2] at h2; simp at h2
  · have h1 := one_le_markedPFRPP_of_mem r ω hj₂ (measurableSet_strictBefore r q p₁.1 p₁.2)
      ⟨hu₂.1, hu₂.2.1, hgt⟩; rw [hu₁.2.2.2.1] at h1; simp at h1

/-- Cumulative lexicographic offset of slice `k` and point index `j` in `PFROmega`. -/
def pfrLexIdx (ω : PFROmega) (k j : ℕ) : ℕ := (∑ m ∈ Finset.range k, (ω m).1) + j

private def pfrDecodePair (ω : PFROmega) (k_in : ℕ) : ℕ × ℕ :=
  let k := natFind0 fun m ↦ k_in - 1 < ∑ i ∈ Finset.range (m + 1), (ω i).1
  @ite (ℕ × ℕ) (∃ m, k_in - 1 < ∑ i ∈ Finset.range (m + 1), (ω i).1)
    (Classical.propDecidable _) (k, (k_in - 1) - ∑ i ∈ Finset.range k, (ω i).1) (0, 0)

private lemma measurable_pfrDecodePair (k_in : ℕ) :
    Measurable fun ω : PFROmega ↦ pfrDecodePair ω k_in := by
  classical
  let P : PFROmega → ℕ → Prop := fun ω k ↦ k_in - 1 < ∑ m ∈ Finset.range (k + 1), (ω m).1
  have hsum : ∀ n : ℕ, Measurable fun ω : PFROmega ↦ ∑ m ∈ Finset.range n, (ω m).1 := fun n ↦
    Finset.measurable_sum (Finset.range n) fun m _ ↦ measurable_fst.comp (measurable_pi_apply m)
  have hP : ∀ k : ℕ, MeasurableSet {ω | P ω k} :=
    fun k ↦ measurableSet_lt measurable_const (hsum (k + 1))
  have hk_meas : Measurable fun ω ↦ natFind0 (P ω) := measurable_natFind0 P hP
  have hEx : MeasurableSet {ω : PFROmega | ∃ m, P ω m} := by
    rw [show {ω : PFROmega | ∃ m, P ω m} = ⋃ m, {ω | P ω m} by ext ω; simp]
    exact MeasurableSet.iUnion hP
  exact Measurable.ite hEx
    (hk_meas.prodMk (measurable_apply_countable (fun k ↦ measurable_const.sub (hsum k)) hk_meas))
    measurable_const

private lemma pfrDecodePair_lexIdx (ω : PFROmega) {k j : ℕ} (hj : j < (ω k).1) :
    pfrDecodePair ω (pfrLexIdx ω k j + 1) = (k, j) := by
  classical
  simp only [pfrDecodePair, pfrLexIdx, Nat.add_sub_cancel]
  have hex : ∃ m, (∑ i ∈ Finset.range k, (ω i).1) + j < ∑ i ∈ Finset.range (m + 1), (ω i).1 :=
    ⟨k, by rw [Finset.sum_range_succ]; omega⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hex h]
  have hfind : natFind0 (fun m ↦ (∑ i ∈ Finset.range k, (ω i).1) + j <
      ∑ i ∈ Finset.range (m + 1), (ω i).1) = k := by
    refine le_antisymm (natFind0_le (P := fun m ↦ (∑ i ∈ Finset.range k, (ω i).1) + j <
      ∑ i ∈ Finset.range (m + 1), (ω i).1) (by rw [Finset.sum_range_succ]; omega))
      (le_of_not_gt fun hlt ↦ ?_)
    have hspec := natFind0_spec hex
    have hle : ∑ i ∈ Finset.range (natFind0 (fun m ↦ (∑ i ∈ Finset.range k, (ω i).1) + j <
        ∑ i ∈ Finset.range (m + 1), (ω i).1) + 1), (ω i).1 ≤ ∑ i ∈ Finset.range k, (ω i).1 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlt) fun _ _ _ ↦ Nat.zero_le _
    omega
  rw [hfind, add_tsub_cancel_left]

private def pfrEncodePred (r q : PMF A) (ω : PFROmega) (n : ℕ) : Prop :=
  1 ≤ n ∧ let p := pfrDecodePair ω n; p.2 < (ω p.1).1 ∧ pfrLexIdx ω p.1 p.2 + 1 = n ∧
    isUniqueMin r q (markedPFRPP r ω) (pfrPt r ω p.1 p.2)

/-- PFR encoder on `PFROmega` selecting the lexicographic index `≥ 1` of the unique minimizer. -/
def pfrEncodeOmega (r q : PMF A) (ω : PFROmega) : ℕ :=
  max 1 (natFind0 (pfrEncodePred r q ω))

/-- PFR decoder on `PFROmega` returning the mark at lexicographic index `k`. -/
def pfrDecodeOmega (r : PMF A) (k : ℕ) (ω : PFROmega) : A :=
  if k = 0 then Classical.arbitrary A else let p := pfrDecodePair ω k; (pfrPt r ω p.1 p.2).2

/-- Finite-alphabet PFR encoder `f_E(q; u) : ℕ` returning a positive integer index `≥ 1`. -/
def pfrEncode (r q : PMF A) (u : ℝ) : ℕ := pfrEncodeOmega r q (pfrCommonRandEquiv.symm u)

theorem pfrEncode_def (r q : PMF A) (u : ℝ) :
    pfrEncode r q u = pfrEncodeOmega r q (pfrCommonRandEquiv.symm u) := by rfl

/-- Finite-alphabet PFR decoder `g_D(k, u) : A` independent of the target `q`. -/
def pfrDecode (r : PMF A) (k : ℕ) (u : ℝ) : A := pfrDecodeOmega r k (pfrCommonRandEquiv.symm u)

omit [MeasurableSpace A] in
theorem pfrDecode_def (r : PMF A) (k : ℕ) (u : ℝ) :
    pfrDecode r k u = pfrDecodeOmega r k (pfrCommonRandEquiv.symm u) := by rfl

/-- The PFR encoder always outputs an integer `≥ 1`. -/
theorem pfrEncode_pos (r q : PMF A) (u : ℝ) : 1 ≤ pfrEncode r q u := le_max_left _ _

/-- Measurability of `pfrEncode r q`. -/
theorem measurable_pfrEncode [MeasurableSingletonClass A] (r q : PMF A) :
    Measurable (pfrEncode r q) := by
  have hP : ∀ n : ℕ, MeasurableSet {ω : PFROmega | pfrEncodePred r q ω n} := fun n ↦ by
    have hp : Measurable fun ω : PFROmega ↦ pfrDecodePair ω n := measurable_pfrDecodePair n
    have hcount : Measurable fun ω : PFROmega ↦ (ω (pfrDecodePair ω n).1).1 :=
      measurable_apply_countable (fun k ↦ measurable_fst.comp (measurable_pi_apply k)) hp.fst
    have hlex : Measurable fun ω : PFROmega ↦
        pfrLexIdx ω (pfrDecodePair ω n).1 (pfrDecodePair ω n).2 + 1 :=
      measurable_apply_countable (fun p : ℕ × ℕ ↦
        ((Finset.measurable_sum (Finset.range p.1) fun m _ ↦
          measurable_fst.comp (measurable_pi_apply m)).add measurable_const).add measurable_const)
        hp
    have hpt : Measurable fun ω : PFROmega ↦
        pfrPt r ω (pfrDecodePair ω n).1 (pfrDecodePair ω n).2 :=
      measurable_apply_countable (fun p : ℕ × ℕ ↦ measurable_pfrPt r p.1 p.2) hp
    rw [show {ω : PFROmega | pfrEncodePred r q ω n} =
        {ω | 1 ≤ n} ∩ {ω | (pfrDecodePair ω n).2 < (ω (pfrDecodePair ω n).1).1} ∩
          {ω | pfrLexIdx ω (pfrDecodePair ω n).1 (pfrDecodePair ω n).2 + 1 = n} ∩
          ((fun ω ↦ (pfrPt r ω (pfrDecodePair ω n).1 (pfrDecodePair ω n).2, markedPFRPP r ω)) ⁻¹'
            {z | isUniqueMin r q z.2 z.1}) by ext ω; simp [pfrEncodePred, and_assoc]]
    exact (((measurableSet_le measurable_const measurable_const).inter
      (measurableSet_lt hp.snd hcount)).inter (measurableSet_eq_fun hlex measurable_const)).inter
      ((measurableSet_isUniqueMin r q).preimage (hpt.prodMk (measurable_markedPFRPP r)))
  exact (measurable_const.max (measurable_natFind0 (pfrEncodePred r q) hP)).comp
    pfrCommonRandEquiv.symm.measurable

/-- Joint measurability of `Function.uncurry (pfrDecode r)`. -/
theorem measurable_pfrDecode (r : PMF A) : Measurable (Function.uncurry (pfrDecode r)) := by
  refine measurable_from_prod_countable_right fun k ↦ ?_
  by_cases hk : k = 0
  · simp [pfrDecode, pfrDecodeOmega, hk]
  · simp only [Function.uncurry_apply_pair, pfrDecode, pfrDecodeOmega, hk, ↓reduceIte]
    exact (measurable_apply_countable (f := fun ω (p : ℕ × ℕ) ↦ (pfrPt r ω p.1 p.2).2)
      (fun p ↦ (measurable_pfrPt r p.1 p.2).snd) (measurable_pfrDecodePair k)).comp
      pfrCommonRandEquiv.symm.measurable

theorem pfrEncode_bound_of_isUniqueMin [MeasurableSingletonClass A] (r q : PMF A) (ω : PFROmega)
    {k₀ j₀ : ℕ} (hj₀ : j₀ < (ω k₀).1)
    (hu₀ : isUniqueMin r q (markedPFRPP r ω) (pfrPt r ω k₀ j₀)) :
    pfrEncodeOmega r q ω = pfrLexIdx ω k₀ j₀ + 1 ∧
      pfrDecodeOmega r (pfrEncodeOmega r q ω) ω = (pfrPt r ω k₀ j₀).2 ∧
      (pfrEncodeOmega r q ω : ℝ≥0∞) ≤
        markedPFRPP r ω (Set.Ioc 0 ((pfrPt r ω k₀ j₀).1 + 1) ×ˢ Set.univ) := by
  classical
  let idx₀ := pfrLexIdx ω k₀ j₀ + 1
  have hdec₀ : pfrDecodePair ω idx₀ = (k₀, j₀) := pfrDecodePair_lexIdx ω hj₀
  have hpred₀ : pfrEncodePred r q ω idx₀ := by
    refine ⟨Nat.succ_pos _, ?_⟩; dsimp only; rw [hdec₀]; exact ⟨hj₀, rfl, hu₀⟩
  have hspec := natFind0_spec ⟨idx₀, hpred₀⟩; set m := natFind0 (pfrEncodePred r q ω)
  have hpeq : pfrDecodePair ω m = (k₀, j₀) :=
    atMostOne_isUniqueMin r q ω hspec.2.1 hj₀ hspec.2.2.2 hu₀
  have hm_eq : m = idx₀ := by have h := hspec.2.2.1; rw [hpeq] at h; exact h.symm
  have henc : pfrEncodeOmega r q ω = idx₀ := by
    dsimp [pfrEncodeOmega]; change max 1 m = idx₀; rw [hm_eq, max_eq_right (Nat.succ_pos _)]
  refine ⟨henc, ?_, ?_⟩
  · rw [henc, pfrDecodeOmega, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero _)), hdec₀]
  · rw [henc]
    have hsum_le : (idx₀ : ℝ≥0∞) ≤ ∑ l ∈ Finset.range (k₀ + 1), ((ω l).1 : ℝ≥0∞) := by
      exact_mod_cast (show idx₀ ≤ ∑ l ∈ Finset.range (k₀ + 1), (ω l).1 by
        dsimp [idx₀, pfrLexIdx]; rw [Finset.sum_range_succ]; omega)
    refine le_trans hsum_le ?_
    rw [markedPFRPP_apply_eq_tsum r ω (measurableSet_Ioc.prod MeasurableSet.univ)]
    refine le_trans ?_ (sum_le_tsum (Finset.range (k₀ + 1)))
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hl_le : (l : ℝ) + 1 ≤ (pfrPt r ω k₀ j₀).1 + 1 := by
      have hl1 : (l : ℝ) ≤ k₀ := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      linarith [(pfrPt_mem_Ioc r ω k₀ j₀).1]
    rw [← show ∑ _ ∈ Finset.range (ω l).1, (1 : ℝ≥0∞) = ((ω l).1 : ℝ≥0∞) by simp]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hmem := pfrPt_mem_Ioc r ω l j
    rw [Set.indicator_of_mem (show pfrPt r ω l j ∈
      Set.Ioc 0 ((pfrPt r ω k₀ j₀).1 + 1) ×ˢ Set.univ from
      ⟨⟨lt_of_le_of_lt (Nat.cast_nonneg l) hmem.1, le_trans hmem.2 hl_le⟩, Set.mem_univ _⟩)]

/-- Indicator of a unique minimizer with mark `y₀` in `markedPFRPP r ω`. -/
def minInd (r q : PMF A) (y₀ : A) (ω : PFROmega) : ℝ≥0∞ :=
  ∫⁻ p, {p : ℝ × A | p.2 = y₀ ∧ isUniqueMin r q (markedPFRPP r ω) p}.indicator
    (fun _ ↦ (1 : ℝ≥0∞)) p ∂(markedPFRPP r ω)

theorem minInd_def (r q : PMF A) (y₀ : A) : minInd r q y₀ = fun ω ↦
    ∫⁻ p, {p : ℝ × A | p.2 = y₀ ∧ isUniqueMin r q (markedPFRPP r ω) p}.indicator
      (fun _ ↦ (1 : ℝ≥0∞)) p ∂(markedPFRPP r ω) := by rfl

theorem minInd_eq_zero_or_exists [MeasurableSingletonClass A] (r q : PMF A) (y₀ : A)
    (ω : PFROmega) :
    minInd r q y₀ ω = 0 ∨ ∃ k₀ j₀, j₀ < (ω k₀).1 ∧ (pfrPt r ω k₀ j₀).2 = y₀ ∧
      isUniqueMin r q (markedPFRPP r ω) (pfrPt r ω k₀ j₀) ∧ minInd r q y₀ ω = 1 := by
  let S : Set (ℝ × A) := {p | p.2 = y₀ ∧ isUniqueMin r q (markedPFRPP r ω) p}
  have hS : MeasurableSet S := (measurableSet_eq_fun measurable_snd measurable_const).inter
    ((measurableSet_isUniqueMin r q).preimage (measurable_id.prodMk measurable_const))
  have htsum : minInd r q y₀ ω =
      ∑' k : ℕ, ∑ j ∈ Finset.range (ω k).1, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (pfrPt r ω k j) :=
    lintegral_markedPFRPP r ω (measurable_one.indicator hS)
  by_cases hex : ∃ k, ∃ j ∈ Finset.range (ω k).1,
      S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (pfrPt r ω k j) ≠ 0
  · obtain ⟨k₀, j₀, hj₀, hf₀⟩ := hex; rw [Finset.mem_range] at hj₀
    have hspec : pfrPt r ω k₀ j₀ ∈ S := by
      by_contra hnu; exact hf₀ (Set.indicator_of_notMem hnu _)
    right; refine ⟨k₀, j₀, hj₀, hspec.1, hspec.2, ?_⟩
    have hunique : ∀ k j, j < (ω k).1 → S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (pfrPt r ω k j) ≠ 0 →
        (k, j) = (k₀, j₀) := fun k j hj h1 ↦ atMostOne_isUniqueMin r q ω hj hj₀ (by
      by_contra hnu
      exact h1 (Set.indicator_of_notMem (fun (h : pfrPt r ω k j ∈ S) ↦ hnu h.2) _)) hspec.2
    rw [htsum, tsum_eq_single k₀ fun k hk ↦ Finset.sum_eq_zero fun j hj ↦ by
        by_contra hne; exact hk (Prod.ext_iff.mp (hunique k j (Finset.mem_range.mp hj) hne)).1,
      Finset.sum_eq_single j₀ (fun j hj hjne ↦ by
        by_contra hne; exact hjne (Prod.ext_iff.mp (hunique k₀ j (Finset.mem_range.mp hj) hne)).2)
        (fun h ↦ absurd (Finset.mem_range.mpr hj₀) h), Set.indicator_of_mem hspec]
  · push Not at hex; left
    rw [htsum]; exact tsum_eq_zero_iff.mpr fun k ↦ Finset.sum_eq_zero fun j hj ↦ hex k j hj

theorem minInd_le_indicator_decode [MeasurableSingletonClass A] (r q : PMF A) (y₀ : A)
    (ω : PFROmega) :
    minInd r q y₀ ω ≤ {ω : PFROmega | pfrDecodeOmega r (pfrEncodeOmega r q ω) ω = y₀}.indicator
      (fun _ ↦ (1 : ℝ≥0∞)) ω := by
  rcases minInd_eq_zero_or_exists r q y₀ ω with h0 | ⟨k₀, j₀, hj₀, hy₀, hu₀, h1⟩
  · rw [h0]; exact bot_le
  · rw [h1, Set.indicator_of_mem (by
      change pfrDecodeOmega r (pfrEncodeOmega r q ω) ω = y₀
      rw [(pfrEncode_bound_of_isUniqueMin r q ω hj₀ hu₀).2.1, hy₀])]

omit [Fintype A] [Nonempty A] in
theorem markedIntensity_leSet [Countable A] [MeasurableSingletonClass A] (r q : PMF A)
    (hsupp : q.support ⊆ r.support) {t : ℝ} (ht : 0 < t) {y₀ : A} (hhas : pfrHasWeight r q y₀) :
    markedIntensity r (leSet r q t y₀) = ENNReal.ofReal (t / pfrWeight r q y₀) := by
  have hw₀ : 0 < pfrWeight r q y₀ := pfrWeight_pos hhas
  rw [markedIntensity, Measure.prod_apply_symm (measurableSet_leSet r q t y₀),
    lintegral_countable']
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hterm : ∀ y' : A,
      (volume.restrict (Set.Ioi (0 : ℝ))) ((fun s ↦ (s, y')) ⁻¹' leSet r q t y₀) * r y' =
        ENNReal.ofReal (t / pfrWeight r q y₀) * q y' := fun y' ↦ by
    by_cases hqy' : q y' = 0
    · have hnot : ¬ pfrHasWeight r q y' := fun h ↦ h.1 hqy'
      have hpre : (fun s : ℝ ↦ (s, y')) ⁻¹' leSet r q t y₀ = ∅ := by ext s; simp [leSet, hnot]
      simp [hpre, hqy']
    · have hy' : pfrHasWeight r q y' :=
        ⟨hqy', by simpa using hsupp ((PMF.mem_support_iff q y').mpr hqy')⟩
      have hw' : 0 < pfrWeight r q y' := pfrWeight_pos hy'
      have hpre : (fun s : ℝ ↦ (s, y')) ⁻¹' leSet r q t y₀ =
          Set.Ioc 0 ((t / pfrWeight r q y₀) * pfrWeight r q y') := by
        ext s; simp only [Set.mem_preimage, leSet, Set.mem_ofPred_eq, Set.mem_Ioc, hy', true_and]
        exact ⟨fun ⟨hs0, hle⟩ ↦ ⟨hs0, (div_le_iff₀ hw').mp hle⟩,
          fun ⟨hs0, hle⟩ ↦ ⟨hs0, (div_le_iff₀ hw').mpr hle⟩⟩
      have hmul_w : pfrWeight r q y' * (r y').toReal = (q y').toReal := by
        dsimp [pfrWeight]
        exact div_mul_cancel₀ _ (ENNReal.toReal_pos hy'.2 (r.apply_ne_top y')).ne'
      rw [hpre, Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self, Real.volume_Ioc, sub_zero,
        ENNReal.ofReal_mul (div_nonneg ht.le hw₀.le), mul_assoc,
        ← ENNReal.ofReal_toReal (r.apply_ne_top y'),
        ← ENNReal.ofReal_mul (pfrWeight_nonneg r q y'),
        hmul_w, ENNReal.ofReal_toReal (q.apply_ne_top y')]
  simp_rw [hterm, ENNReal.tsum_mul_left, q.tsum_coe, mul_one]

private lemma coe_expNeg_ofReal {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.expNeg (ENNReal.ofReal x) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x)) := by
  rw [ENNReal.ofReal_eq_coe_nnreal hx, ENNReal.expNeg_coe]; rfl

private lemma lintegral_expNeg_div_Ioi {w : ℝ} (hw : 0 < w) :
    ∫⁻ t in Set.Ioi (0 : ℝ), (ENNReal.expNeg (ENNReal.ofReal (t / w)) : ℝ≥0∞) ∂volume =
      ENNReal.ofReal w := by
  have h1 : (fun t : ℝ ↦ (ENNReal.expNeg (ENNReal.ofReal (t / w)) : ℝ≥0∞)) =ᵐ[
      volume.restrict (Set.Ioi 0)] fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-(1 / w) * t)) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      dsimp only
      rw [coe_expNeg_ofReal (div_nonneg (le_of_lt ht) hw.le), div_eq_inv_mul, one_div, neg_mul]
  have ha : -(1 / w) < 0 := neg_lt_zero.mpr (one_div_pos.mpr hw)
  rw [lintegral_congr_ae h1, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_exp_mul_Ioi (a := -(1 / w)) ha 0)
      (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    integral_exp_mul_Ioi (a := -(1 / w)) ha 0,
    show -Real.exp (-(1 / w) * 0) / -(1 / w) = w by simp]

omit [Fintype A] [Nonempty A] in
theorem isUniqueMin_add_dirac_iff [Countable A] [MeasurableSingletonClass A]
    (r q : PMF A) (ξ : Measure (ℝ × A)) (hfin : isSliceFinite ξ) {t : ℝ} (ht : 0 < t)
    {y : A} (hhas : pfrHasWeight r q y) :
    isUniqueMin r q (ξ + Measure.dirac (t, y)) (t, y) ↔ ξ (leSet r q t y) = 0 := by
  have hsb : (ξ + Measure.dirac (t, y)) (strictBefore r q t y) = ξ (strictBefore r q t y) := by
    rw [add_apply, Measure.dirac_apply' _ (measurableSet_strictBefore r q t y),
      Set.indicator_of_notMem (by simp [strictBefore]), add_zero]
  have htie : (ξ + Measure.dirac (t, y)) (tieSet r q t y) = ξ (tieSet r q t y) + 1 := by
    rw [add_apply, Measure.dirac_apply' _ (measurableSet_tieSet r q t y),
      Set.indicator_of_mem (⟨ht, hhas, rfl⟩ : (t, y) ∈ tieSet r q t y)]; simp
  simp only [isUniqueMin, ht, hhas, isSliceFinite_add_dirac hfin (t, y), hsb, htie, true_and,
    leSet_eq_union]
  refine ⟨fun ⟨hs0, ht1⟩ ↦ measure_union_null hs0 ?_, fun hnull ↦
    ⟨measure_mono_null Set.subset_union_left hnull,
      by rw [measure_mono_null Set.subset_union_right hnull, zero_add]⟩⟩
  simpa [ENNReal.add_sub_cancel_right (by norm_num : (1 : ℝ≥0∞) ≠ ∞)] using
    congrArg (· - (1 : ℝ≥0∞)) ht1

theorem measurable_markedPFRPP_add_dirac (r : PMF A) :
    Measurable fun z : (ℝ × A) × PFROmega ↦ markedPFRPP r z.2 + Measure.dirac z.1 :=
  Measure.measurable_measure.mpr fun _s hs ↦
    ((Measure.measurable_coe hs).comp ((measurable_markedPFRPP r).comp measurable_snd)).add
      ((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp measurable_fst))

theorem measurable_minInd [MeasurableSingletonClass A] (r q : PMF A) (y₀ : A) :
    Measurable (minInd r q y₀) := by
  have htsum : minInd r q y₀ = fun ω ↦ ∑' k : ℕ, ∑ j ∈ Finset.range (ω k).1,
      {p : ℝ × A | p.2 = y₀ ∧ isUniqueMin r q (markedPFRPP r ω) p}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) (pfrPt r ω k j) := by
    ext ω
    exact lintegral_markedPFRPP r ω (measurable_one.indicator
      ((measurableSet_eq_fun measurable_snd measurable_const).inter
        ((measurableSet_isUniqueMin r q).preimage (measurable_id.prodMk measurable_const))))
  rw [htsum]
  refine Measurable.tsum fun k ↦ measurable_apply_countable
    (f := fun ω n ↦ ∑ j ∈ Finset.range n,
      {p : ℝ × A | p.2 = y₀ ∧ isUniqueMin r q (markedPFRPP r ω) p}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) (pfrPt r ω k j))
    (fun n ↦ Finset.measurable_sum (Finset.range n) fun j _ ↦ by
      have hSet : MeasurableSet {ω : PFROmega |
          (pfrPt r ω k j).2 = y₀ ∧ isUniqueMin r q (markedPFRPP r ω) (pfrPt r ω k j)} :=
        (measurableSet_eq_fun (measurable_pfrPt r k j).snd measurable_const).inter
          ((measurableSet_isUniqueMin r q).preimage
            ((measurable_pfrPt r k j).prodMk (measurable_markedPFRPP r)))
      have heq : (fun ω : PFROmega ↦ {p : ℝ × A | p.2 = y₀ ∧
            isUniqueMin r q (markedPFRPP r ω) p}.indicator (fun _ ↦ (1 : ℝ≥0∞))
            (pfrPt r ω k j)) =
          {ω : PFROmega | (pfrPt r ω k j).2 = y₀ ∧
            isUniqueMin r q (markedPFRPP r ω)
              (pfrPt r ω k j)}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        classical
        ext ω
        by_cases h : (pfrPt r ω k j).2 = y₀ ∧ isUniqueMin r q (markedPFRPP r ω) (pfrPt r ω k j)
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
      rw [heq]; exact measurable_one.indicator hSet)
    (measurable_fst.comp (measurable_pi_apply k))

theorem lintegral_minInd_eq [MeasurableSingletonClass A] (r q : PMF A)
    (hsupp : q.support ⊆ r.support) (y₀ : A) :
    ∫⁻ ω, minInd r q y₀ ω ∂pfrOmegaMeasure = q y₀ := by
  let S : Set ((ℝ × A) × Measure (ℝ × A)) := {z | z.1.2 = y₀ ∧ isUniqueMin r q z.2 z.1}
  let g : (ℝ × A) × Measure (ℝ × A) → ℝ≥0∞ := S.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_one.indicator
    ((measurableSet_eq_fun measurable_fst.snd measurable_const).inter
      (measurableSet_isUniqueMin r q))
  have hm := (isPoissonRandomMeasure_markedPFRPP r).lintegral_mecke hg
  change ∫⁻ ω, ∫⁻ p, g (p, markedPFRPP r ω) ∂(markedPFRPP r ω) ∂pfrOmegaMeasure = _ at hm
  change ∫⁻ ω, ∫⁻ p, g (p, markedPFRPP r ω) ∂(markedPFRPP r ω) ∂pfrOmegaMeasure = _
  have hm_int : Measurable fun p : ℝ × A ↦
      ∫⁻ ω, g (p, markedPFRPP r ω + Measure.dirac p) ∂pfrOmegaMeasure :=
    Measurable.lintegral_prod_right'
      (hg.comp (measurable_fst.prodMk (measurable_markedPFRPP_add_dirac r)))
  rw [hm, markedIntensity, lintegral_prod_symm _ hm_int.aemeasurable, lintegral_countable']
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hother : ∀ y : A, y ≠ y₀ →
      (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ ω, g ((t, y), markedPFRPP r ω + Measure.dirac (t, y))
        ∂pfrOmegaMeasure ∂volume) * r y = 0 := fun y hy ↦ by
    have hz : ∀ t ω, g ((t, y), markedPFRPP r ω + Measure.dirac (t, y)) = 0 := fun t ω ↦
      Set.indicator_of_notMem (fun (h : ((t, y), _) ∈ S) ↦ hy h.1) _
    simp [hz]
  rw [tsum_eq_single y₀ hother]
  by_cases hqy₀ : q y₀ = 0
  · have hnot : ¬ pfrHasWeight r q y₀ := fun h ↦ h.1 hqy₀
    have hz : ∀ t ω, g ((t, y₀), markedPFRPP r ω + Measure.dirac (t, y₀)) = 0 := fun t ω ↦
      Set.indicator_of_notMem (fun (h : ((t, y₀), _) ∈ S) ↦ hnot h.2.2.1) _
    simp [hz, hqy₀]
  · have hy₀ : pfrHasWeight r q y₀ :=
      ⟨hqy₀, by simpa using hsupp ((PMF.mem_support_iff q y₀).mpr hqy₀)⟩
    have hinner : ∀ t ∈ Set.Ioi (0 : ℝ),
        (∫⁻ ω, g ((t, y₀), markedPFRPP r ω + Measure.dirac (t, y₀)) ∂pfrOmegaMeasure) =
          (ENNReal.expNeg (ENNReal.ofReal (t / pfrWeight r q y₀)) : ℝ≥0∞) := fun t ht ↦ by
      have heq_ind : (fun ω ↦ g ((t, y₀), markedPFRPP r ω + Measure.dirac (t, y₀))) =
          {ω : PFROmega | markedPFRPP r ω (leSet r q t y₀) = 0}.indicator 1 := by
        ext ω; dsimp only [g]
        by_cases hA : markedPFRPP r ω (leSet r q t y₀) = 0
        · rw [Set.indicator_of_mem (⟨rfl, (isUniqueMin_add_dirac_iff r q _
            (isSliceFinite_markedPFRPP r ω) ht hy₀).mpr hA⟩ :
              ((t, y₀), markedPFRPP r ω + Measure.dirac (t, y₀)) ∈ S),
            Set.indicator_of_mem (s := {ω | markedPFRPP r ω (leSet r q t y₀) = 0}) hA]; rfl
        · rw [Set.indicator_of_notMem (fun (h : ((t, y₀), _) ∈ S) ↦ hA
            ((isUniqueMin_add_dirac_iff r q _ (isSliceFinite_markedPFRPP r ω) ht hy₀).mp h.2)),
            Set.indicator_of_notMem (s := {ω | markedPFRPP r ω (leSet r q t y₀) = 0}) hA]
      have hm_set : MeasurableSet {ω : PFROmega | markedPFRPP r ω (leSet r q t y₀) = 0} :=
        measurableSet_eq_fun ((Measure.measurable_coe (measurableSet_leSet r q t y₀)).comp
          (measurable_markedPFRPP r)) measurable_const
      rw [heq_ind, lintegral_indicator_one hm_set]
      have hvoid :=
        (isPoissonRandomMeasure_markedPFRPP r).voidProb_eq (measurableSet_leSet r q t y₀)
      rw [Measure.voidProb_def] at hvoid; rw [hvoid, markedIntensity_leSet r q hsupp ht hy₀]
    have hmul_w : pfrWeight r q y₀ * (r y₀).toReal = (q y₀).toReal := by
      dsimp [pfrWeight]
      exact div_mul_cancel₀ _ (ENNReal.toReal_pos hy₀.2 (r.apply_ne_top y₀)).ne'
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      lintegral_expNeg_div_Ioi (pfrWeight_pos hy₀),
      ← ENNReal.ofReal_toReal (r.apply_ne_top y₀),
      ← ENNReal.ofReal_mul (pfrWeight_nonneg r q y₀),
      hmul_w, ENNReal.ofReal_toReal (q.apply_ne_top y₀)]

end PoissonFuncRepBase
end Papers.arxiv_2408_15015
end

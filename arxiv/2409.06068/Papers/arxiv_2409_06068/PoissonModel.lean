module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Alexeev, Dustin G. Mixon, "The nerd
   snipers problem", arXiv:2409.06068, https://arxiv.org/abs/2409.06068. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.FactorialMoment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2409_06068.SnipingGeometry

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Covariance
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Poisson Point Process Model and Inclusion–Exclusion

This module formalizes the planar unit-intensity Poisson point process model for the nerd snipers
problem on `EuclideanSpace ℝ (Fin 2)`:

- **Almost-sure simplicity**: `IsPoissonRandomMeasure.ae_isSimple` on `EuclideanSpace ℝ (Fin 2)`
  for any locally finite atomless intensity measure.
- **Point-process sniping counts and expectations**: `snipeOriginSet`, `snipeCount`,
  `snipeSubsetCount`, `cCoeff`, and `unscathedProb`, with parametric Campbell–Mecke factorial
  moment reduction (`cCoeff n = 0` for `n ≥ 6`, `unscathedProb = cCoeff 2 - cCoeff 3 + cCoeff 4 -
  cCoeff 5`, `cCoeff n = (n : ℝ)⁻¹ * ∫ r in YSet n, Real.exp (-sniperDiskVol r)`, and
  `cCoeff 1 = 1`).

## Main declarations

- `Papers.«arxiv-2409.06068».IsPoissonRandomMeasure.ae_isSimple`,
  `Papers.«arxiv-2409.06068».snipeOriginSet`,
  `Papers.«arxiv-2409.06068».snipeCount`,
  `Papers.«arxiv-2409.06068».snipeSubsetCount`,
  `Papers.«arxiv-2409.06068».cCoeff`,
  `Papers.«arxiv-2409.06068».unscathedProb`,
  `Papers.«arxiv-2409.06068».cCoeff_eq_zero_of_six_le`,
  `Papers.«arxiv-2409.06068».cCoeff_eq_counterclockwise_integral`,
  `Papers.«arxiv-2409.06068».cCoeff_one_eq_one`,
  `Papers.«arxiv-2409.06068».unscathedProb_eq_one_add_alternating_sum`,
  `Papers.«arxiv-2409.06068».unscathedProb_eq_alternating_sum`.

## Source correspondence

- `main.tex`, Section 2.

-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Real ProbabilityTheory Topology

namespace Papers.arxiv_2409_06068

/-! ### 1. Joint Measurability, Parametric Factorial Campbell–Mecke, and Simplicity -/

section PoissonTools

private def locallyFiniteSet : Set (Measure (EuclideanSpace ℝ (Fin 2))) :=
  {μ | ∀ k : ℕ, μ (Metric.closedBall 0 (k : ℝ)) < ∞}

private lemma measurableSet_locallyFiniteSet : MeasurableSet locallyFiniteSet := by
  have heq : locallyFiniteSet = ⋂ k : ℕ, {μ : Measure (EuclideanSpace ℝ (Fin 2)) |
      μ (Metric.closedBall 0 (k : ℝ)) < ∞} := by ext μ; simp [locallyFiniteSet]
  rw [heq]; exact MeasurableSet.iInter fun k ↦
    measurableSet_lt (Measure.measurable_coe Metric.isClosed_closedBall.measurableSet)
      measurable_const

private lemma volume_mem_locallyFiniteSet :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) ∈ locallyFiniteSet := fun k ↦
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (k : ℝ)).measure_lt_top

private lemma ae_mem_locallyFiniteSet {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {Λ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasureOnCompacts Λ] (hp : IsPoissonRandomMeasure P N Λ) :
    ∀ᵐ ω ∂P, N ω ∈ locallyFiniteSet :=
  ae_all_iff.mpr fun k ↦ hp.ae_lt_top Metric.isClosed_closedBall.measurableSet
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (k : ℝ)).measure_lt_top

private lemma add_finset_dirac_mem_locallyFiniteSet {q : ℕ}
    {y : Fin q → EuclideanSpace ℝ (Fin 2)} {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    (hμ : μ ∈ locallyFiniteSet) : (μ + ∑ i : Fin q, Measure.dirac (y i)) ∈ locallyFiniteSet := by
  intro k; rw [add_apply]
  have : IsFiniteMeasure (∑ i : Fin q, Measure.dirac (y i)) := inferInstance
  exact ENNReal.add_lt_top.mpr ⟨hμ k, measure_lt_top _ _⟩

private lemma locallyFiniteSet_isLocallyFiniteMeasure
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} (hμ : μ ∈ locallyFiniteSet) :
    IsLocallyFiniteMeasure μ := ⟨fun x ↦ by
  let k := ⌈‖x‖⌉₊ + 1
  refine ⟨Metric.ball 0 (k : ℝ), Metric.isOpen_ball.mem_nhds ?_,
    (measure_mono Metric.ball_subset_closedBall).trans_lt (hμ k)⟩
  rw [Metric.mem_ball, dist_zero_right]; push_cast [k]
  exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)⟩

private def closedBallUnion {q : ℕ} (y : Fin q → EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) := ⋃ i, Metric.closedBall (y i) ‖y i‖

private lemma measurableSet_closedBallUnion {q : ℕ} (y : Fin q → EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet (closedBallUnion y) :=
  MeasurableSet.iUnion fun _ ↦ Metric.isClosed_closedBall.measurableSet

private def openBallUnion {q : ℕ} (m : ℕ) (y : Fin q → EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) := ⋃ i, Metric.ball (y i) (‖y i‖ + 1 / ((m : ℝ) + 1))

private lemma antitone_openBallUnion {q : ℕ} (y : Fin q → EuclideanSpace ℝ (Fin 2)) :
    Antitone (fun m ↦ openBallUnion m y) := fun m n hmn z hz ↦ by
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz; refine mem_iUnion.mpr ⟨i, Metric.mem_ball.mpr ?_⟩
  have hrad : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
  linarith [Metric.mem_ball.mp hi]

private lemma iInter_openBallUnion {q : ℕ} (y : Fin q → EuclideanSpace ℝ (Fin 2)) :
    (⋂ m : ℕ, openBallUnion m y) = closedBallUnion y := by
  ext z; simp only [mem_iInter, openBallUnion, closedBallUnion, mem_iUnion, Metric.mem_ball,
    Metric.mem_closedBall]; constructor
  · intro hz; rcases Nat.eq_zero_or_pos q with rfl | hq
    · obtain ⟨i, _⟩ := hz 0; exact Fin.elim0 i
    · have : ∀ m : ℕ, ∃ i : Fin q, dist z (y i) < ‖y i‖ + 1 / ((m : ℝ) + 1) := hz
      choose f hf using this; obtain ⟨i₀, hi₀_inf⟩ := Finite.exists_infinite_fiber f
      refine ⟨i₀, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      obtain ⟨m, hm_eq, hm_gt⟩ : ∃ m, f m = i₀ ∧ N < m := by
        by_contra hnone; push Not at hnone
        have hfin : (f ⁻¹' {i₀}).Finite := (Finset.finite_toSet (Finset.range (N + 1))).subset
          fun m hm ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (hnone m hm)))
        exact (infinite_coe_iff.mp hi₀_inf) hfin
      have h1 : dist z (y i₀) < ‖y i₀‖ + 1 / ((m : ℝ) + 1) := hm_eq ▸ hf m
      have h2 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      linarith
  · rintro ⟨i, hi⟩ m; exact ⟨i, lt_of_le_of_lt hi (lt_add_of_pos_right _ (by positivity))⟩

private lemma measurable_measure_open_prod {Y E : Type*} [TopologicalSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [TopologicalSpace E] [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {O : Set (Y × E)} (hO : IsOpen O) :
    Measurable fun p : Y × Measure E ↦ p.2 {z | (p.1, z) ∈ O} := by
  classical
  let BY := TopologicalSpace.countableBasis Y; let BE := TopologicalSpace.countableBasis E
  have : Countable BY := (TopologicalSpace.countable_countableBasis Y).to_subtype
  have : Countable BE := (TopologicalSpace.countable_countableBasis E).to_subtype
  let P := {q : BY × BE // (q.1 : Set Y) ×ˢ (q.2 : Set E) ⊆ O}
  let enc := Encodable.ofCountable P
  let A' (m : ℕ) : Set Y :=
    match @Encodable.decode P enc m with | none => ∅ | some q => (q.1.1 : Set Y)
  let C' (m : ℕ) : Set E :=
    match @Encodable.decode P enc m with | none => ∅ | some q => (q.1.2 : Set E)
  have hA'_open (m : ℕ) : IsOpen (A' m) := by
    dsimp [A']; cases @Encodable.decode P enc m with
    | none => exact isOpen_empty
    | some q => exact TopologicalSpace.isOpen_of_mem_countableBasis q.1.1.2
  have hC'_open (m : ℕ) : IsOpen (C' m) := by
    dsimp [C']; cases @Encodable.decode P enc m with
    | none => exact isOpen_empty
    | some q => exact TopologicalSpace.isOpen_of_mem_countableBasis q.1.2.2
  have hsec_eq (y : Y) : {z : E | (y, z) ∈ O} = ⋃ m : ℕ, if y ∈ A' m then C' m else ∅ := by
    ext z; simp only [mem_ofPred_eq, mem_iUnion]; constructor
    · intro hyz
      obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp (hO.mem_nhds hyz)
      obtain ⟨u, huB, hyu, huU⟩ := (TopologicalSpace.isBasis_countableBasis Y).mem_nhds_iff.mp hU
      obtain ⟨v, hvB, hzv, hvV⟩ := (TopologicalSpace.isBasis_countableBasis E).mem_nhds_iff.mp hV
      let q : P := ⟨(⟨u, huB⟩, ⟨v, hvB⟩), (prod_mono huU hvV).trans hUV⟩
      refine ⟨@Encodable.encode P enc q, ?_⟩
      have hdec : @Encodable.decode P enc (@Encodable.encode P enc q) = some q :=
        @Encodable.encodek P enc q
      have hA : A' (@Encodable.encode P enc q) = u := by simp [A', hdec, q]
      have hC : C' (@Encodable.encode P enc q) = v := by simp [C', hdec, q]
      simp [hA, hC, hyu, hzv]
    · rintro ⟨m, hm⟩; cases hdec : @Encodable.decode P enc m with
      | none => simp [C', hdec] at hm
      | some q =>
        simp only [A', C', hdec] at hm
        by_cases hy : y ∈ (q.1.1 : Set Y)
        · simp only [hy, ↓reduceIte] at hm; exact q.2 ⟨hy, hm⟩
        · simp [hy] at hm
  let W (k : ℕ) (y : Y) : Set E := ⋃ i : Fin k, if y ∈ A' i then C' i else ∅
  have hW_meas (k : ℕ) : Measurable fun p : Y × Measure E ↦ p.2 (W k p.1) := by
    let mask (y : Y) : Fin k → Bool := fun i ↦ if y ∈ A' i then true else false
    have hmask : Measurable mask := measurable_pi_iff.mpr fun i ↦
      Measurable.ite (hA'_open i).measurableSet measurable_const measurable_const
    let S (v : Fin k → Bool) : Set E := ⋃ i : Fin k, if v i = true then C' i else ∅
    have hS_open (v : Fin k → Bool) : IsOpen (S v) :=
      isOpen_iUnion fun i ↦ by split_ifs <;> [exact hC'_open i; exact isOpen_empty]
    have hdecomp : (fun p : Y × Measure E ↦ p.2 (W k p.1)) = fun p ↦ ∑ v : Fin k → Bool,
        ({y : Y | mask y = v}.indicator (fun _ ↦ p.2 (S v)) p.1) := by
      ext ⟨y, μ⟩; rw [Finset.sum_eq_single (mask y)]
      · have hWS : W k y = S (mask y) := by ext z; simp [W, S, mask]
        simp [hWS]
      · intro v _ hv; simp [hv.symm]
      · simp
    rw [hdecomp]; refine Finset.measurable_sum _ fun v _ ↦ ?_
    have hm_set : MeasurableSet {p : Y × Measure E | mask p.1 = v} :=
      (measurableSet_singleton v).preimage (hmask.comp measurable_fst)
    have hpt : (fun p : Y × Measure E ↦ {y : Y | mask y = v}.indicator (fun _ ↦ p.2 (S v)) p.1) =
        {p : Y × Measure E | mask p.1 = v}.indicator (fun p ↦ p.2 (S v)) := by
      ext ⟨y, μ⟩; by_cases hy : mask y = v <;> simp [hy]
    rw [hpt]; exact ((Measure.measurable_coe (hS_open v).measurableSet).comp
      measurable_snd).indicator hm_set
  have hsup : (fun p : Y × Measure E ↦ p.2 {z | (p.1, z) ∈ O}) =
      fun p ↦ ⨆ k : ℕ, p.2 (W k p.1) := by
    ext ⟨y, μ⟩
    have hmono : Monotone (fun k ↦ W k y) := fun k₁ k₂ hk z hz ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp hz; exact mem_iUnion.mpr ⟨⟨i.1, i.2.trans_le hk⟩, hi⟩
    have hunion : (⋃ k : ℕ, W k y) = {z | (y, z) ∈ O} := by
      rw [hsec_eq y]; ext z; simp only [mem_iUnion, W]
      exact ⟨fun ⟨k, i, hi⟩ ↦ ⟨i.1, hi⟩, fun ⟨m, hm⟩ ↦ ⟨m + 1, ⟨m, Nat.lt_succ_self m⟩, hm⟩⟩
    rw [← hunion]; exact tendsto_nhds_unique (tendsto_measure_iUnion_atTop hmono)
      (tendsto_atTop_iSup fun k₁ k₂ hk ↦ measure_mono (hmono hk))
  rw [hsup]; exact Measurable.iSup hW_meas

private lemma measurable_closedBallUnion_eval (q : ℕ) :
    Measurable fun p : (Fin q → EuclideanSpace ℝ (Fin 2)) × Measure (EuclideanSpace ℝ (Fin 2)) ↦
      locallyFiniteSet.indicator (fun μ ↦ μ (closedBallUnion p.1)) p.2 := by
  have hm_open (m : ℕ) : Measurable fun p : (Fin q → EuclideanSpace ℝ (Fin 2)) ×
      Measure (EuclideanSpace ℝ (Fin 2)) ↦ p.2 (openBallUnion m p.1) := by
    let O : Set ((Fin q → EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 2)) :=
      {r | ∃ i : Fin q, dist r.2 (r.1 i) < ‖r.1 i‖ + 1 / ((m : ℝ) + 1)}
    have hO : IsOpen O := by
      have heq : O = ⋃ i : Fin q, {r | dist r.2 (r.1 i) < ‖r.1 i‖ + 1 / ((m : ℝ) + 1)} := by
        ext r; simp [O]
      rw [heq]; refine isOpen_iUnion fun i ↦ isOpen_lt
        (continuous_snd.dist ((continuous_apply i).comp continuous_fst))
        (((continuous_apply i).comp continuous_fst).norm.add continuous_const)
    have hOeq : (fun p : (Fin q → EuclideanSpace ℝ (Fin 2)) × Measure (EuclideanSpace ℝ (Fin 2)) ↦
        p.2 (openBallUnion m p.1)) = fun p ↦ p.2 {z | (p.1, z) ∈ O} := by
      ext ⟨y, μ⟩; congr 2; ext z; simp [O, openBallUnion]
    rw [hOeq]; exact measurable_measure_open_prod hO
  have heq : (fun p : (Fin q → EuclideanSpace ℝ (Fin 2)) × Measure (EuclideanSpace ℝ (Fin 2)) ↦
      locallyFiniteSet.indicator (fun μ ↦ μ (closedBallUnion p.1)) p.2) =
      {p : (Fin q → EuclideanSpace ℝ (Fin 2)) × Measure (EuclideanSpace ℝ (Fin 2)) |
        p.2 ∈ locallyFiniteSet}.indicator (fun p ↦ ⨅ m : ℕ, p.2 (openBallUnion m p.1)) := by
    ext ⟨y, μ⟩; by_cases hμ : μ ∈ locallyFiniteSet
    · simp only [mem_ofPred_eq, hμ, indicator_of_mem]
      have hmeas (m : ℕ) : NullMeasurableSet (openBallUnion m y) μ :=
        (isOpen_iUnion fun _ ↦ Metric.isOpen_ball).measurableSet.nullMeasurableSet
      have hfin0 : μ (openBallUnion 0 y) ≠ ∞ := by
        let k : ℕ := if h : 0 < q then ⌈Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
          (fun i : Fin q ↦ 2 * ‖y i‖ + 1)⌉₊ else 0
        have hsub : openBallUnion 0 y ⊆ Metric.closedBall 0 (k : ℝ) := by
          rcases Nat.eq_zero_or_pos q with rfl | hq
          · simp [openBallUnion]
          · intro z hz; obtain ⟨i, hi⟩ := mem_iUnion.mp hz
            rw [Metric.mem_closedBall, dist_zero_right]
            have h1 : dist z (y i) < ‖y i‖ + 1 := by simpa using Metric.mem_ball.mp hi
            have h2 : ‖z‖ ≤ dist z (y i) + ‖y i‖ := by
              simpa [dist_zero_right] using dist_triangle z (y i) 0
            have hsup : 2 * ‖y i‖ + 1 ≤ Finset.univ.sup' ⟨⟨0, hq⟩, Finset.mem_univ _⟩
                (fun j : Fin q ↦ 2 * ‖y j‖ + 1) :=
              Finset.le_sup' (fun j : Fin q ↦ 2 * ‖y j‖ + 1) (Finset.mem_univ i)
            have hk_eq : k = ⌈Finset.univ.sup' ⟨⟨0, hq⟩, Finset.mem_univ _⟩
                (fun j : Fin q ↦ 2 * ‖y j‖ + 1)⌉₊ := by simp [k, hq]
            linarith [hk_eq ▸ hsup.trans (Nat.le_ceil _)]
        exact ((measure_mono hsub).trans_lt (hμ k)).ne
      rw [← iInter_openBallUnion y]
      exact (antitone_openBallUnion y).measure_iInter hmeas ⟨0, hfin0⟩
    · simp [hμ]
  rw [heq]; exact (Measurable.iInf hm_open).indicator
    (measurableSet_locallyFiniteSet.preimage measurable_snd)

@[fun_prop] theorem measurable_sniperDiskVol (n : ℕ) : Measurable (sniperDiskVol (n := n)) := by
  have hm := (measurable_closedBallUnion_eval n).comp
    (measurable_id.prodMk (measurable_const (a := (volume : Measure (EuclideanSpace ℝ (Fin 2))))))
  have heq : sniperDiskVol (n := n) = fun r ↦ (locallyFiniteSet.indicator
      (fun μ ↦ μ (closedBallUnion r)) (volume : Measure (EuclideanSpace ℝ (Fin 2)))).toReal := by
    ext r; simp [sniperDiskVol_def, closedBallUnion, volume_mem_locallyFiniteSet, measureReal_def]
  rw [heq]; exact hm.ennreal_toReal

private def lintegralTruncParam' {α X : Type*} [MeasurableSpace X] (Λ : Measure X) [SigmaFinite Λ]
    (h : α × X × Measure X → ℝ≥0∞) (p : α × Measure X) : ℝ≥0∞ :=
  ∑' n, {q : α × Measure X | q.2 (disjointed (spanningSets Λ) n) < ∞}.indicator
    (fun q ↦ ∫⁻ y in disjointed (spanningSets Λ) n, h (q.1, y, q.2) ∂q.2) p

private lemma measurable_lintegralTruncParam' {α X : Type*} [MeasurableSpace α] [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] {h : α × X × Measure X → ℝ≥0∞} (hh : Measurable h) :
    Measurable (lintegralTruncParam' Λ h) :=
  Measurable.tsum fun n ↦ Measure.measurable_indicator_lt_top_setLIntegral_param
    (MeasurableSet.disjointed (measurableSet_spanningSets Λ) n) hh

private lemma lintegralTruncParam'_eq_of_lt_top {α X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] (h : α × X × Measure X → ℝ≥0∞) (a : α) (μ : Measure X)
    (hfin : ∀ n, μ (disjointed (spanningSets Λ) n) < ∞) :
    lintegralTruncParam' Λ h (a, μ) = ∫⁻ y, h (a, y, μ) ∂μ := by
  have hterm (n : ℕ) : {q : α × Measure X | q.2 (disjointed (spanningSets Λ) n) < ∞}.indicator
      (fun q ↦ ∫⁻ y in disjointed (spanningSets Λ) n, h (q.1, y, q.2) ∂q.2) (a, μ) =
      ∫⁻ y in disjointed (spanningSets Λ) n, h (a, y, μ) ∂μ := by simp [hfin n]
  dsimp [lintegralTruncParam']; simp_rw [hterm]
  rw [← lintegral_sum_measure, ← Measure.restrict_iUnion (disjoint_disjointed _)
    (MeasurableSet.disjointed (measurableSet_spanningSets Λ)),
    iUnion_disjointed, iUnion_spanningSets, Measure.restrict_univ]

private def iteratedTruncParam' {X : Type*} [MeasurableSpace X] (Λ : Measure X) [SigmaFinite Λ] :
    (q : ℕ) → ∀ {α : Type _}, (α × (Fin q → X) → ℝ≥0∞) → α × Measure X → ℝ≥0∞
  | 0, _, h, p => h (p.1, Fin.elim0)
  | q + 1, _, h, p => lintegralTruncParam' Λ (fun r : _ × X × Measure X ↦
      iteratedTruncParam' Λ q (fun s : (_ × X) × (Fin q → X) ↦
        h (s.1.1, Fin.cons s.1.2 s.2)) ((r.1, r.2.1), r.2.2)) p

private lemma measurable_iteratedTruncParam' {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] :
    ∀ (q : ℕ) {α : Type _} [MeasurableSpace α] {h : α × (Fin q → X) → ℝ≥0∞},
      Measurable h → Measurable (iteratedTruncParam' Λ q h)
  | 0, _, _, h, hh => hh.comp (measurable_fst.prodMk measurable_const)
  | q + 1, α, _, h, hh => by
      have hcons : Measurable fun p : X × (Fin q → X) ↦
          (Fin.cons p.1 p.2 : Fin (q + 1) → X) := measurable_pi_iff.mpr
        (Fin.cases measurable_fst fun i ↦ (measurable_pi_apply i).comp measurable_snd)
      have hm_ih := measurable_iteratedTruncParam' Λ q (by
        simpa [Function.comp_def] using hh.comp ((measurable_fst.comp measurable_fst).prodMk
          (hcons.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
      change Measurable (lintegralTruncParam' Λ (iteratedTruncParam' Λ q
        (fun s : (α × X) × (Fin q → X) ↦ h (s.1.1, Fin.cons s.1.2 s.2)) ∘
          fun r : α × X × Measure X ↦ ((r.1, r.2.1), r.2.2)))
      exact measurable_lintegralTruncParam' Λ (hm_ih.comp
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
          (measurable_snd.comp measurable_snd)))

private def iteratedLIntegral' {X : Type*} [MeasurableSpace X] :
    (q : ℕ) → Measure X → ((Fin q → X) → ℝ≥0∞) → ℝ≥0∞
  | 0, _, g => g Fin.elim0
  | q + 1, ξ, g => ∫⁻ x, iteratedLIntegral' q ξ (fun y ↦ g (Fin.cons x y)) ∂ξ

private lemma iteratedTruncParam'_eq_of_lt_top {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] :
    ∀ (q : ℕ) {α : Type _} (h : α × (Fin q → X) → ℝ≥0∞) (a : α) (μ : Measure X),
      (∀ n, μ (disjointed (spanningSets Λ) n) < ∞) →
        iteratedTruncParam' Λ q h (a, μ) = iteratedLIntegral' q μ (fun y ↦ h (a, y))
  | 0, _, _, _, _, _ => rfl
  | q + 1, _, h, a, μ, hfin => by
      dsimp [iteratedTruncParam', iteratedLIntegral']
      rw [lintegralTruncParam'_eq_of_lt_top Λ _ a μ hfin]
      exact lintegral_congr fun x ↦ iteratedTruncParam'_eq_of_lt_top Λ q _ (a, x) μ hfin

private lemma ae_disjointed_spanningSets_lt_top' {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X} [SigmaFinite Λ]
    (hp : IsPoissonRandomMeasure P N Λ) : ∀ᵐ ω ∂P, ∀ n, N ω (disjointed (spanningSets Λ) n) < ∞ :=
  ae_all_iff.mpr fun n ↦ hp.ae_lt_top (MeasurableSet.disjointed (measurableSet_spanningSets Λ) n)
    ((measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top Λ n))

private lemma factorialLIntegral_zero_fun' {X : Type*} [MeasurableSpace X] :
    ∀ (m : ℕ) (ν : Measure X), factorialLIntegral m ν (fun _ ↦ 0) = 0
  | 0, _ => by simp | m + 1, ν => by simp [factorialLIntegral_zero_fun' m]

private lemma factorialLIntegral_restrict_compl_singleton' {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (q : ℕ) (ξ : Measure X) (x : X) (g : (Fin q → X) → ℝ≥0∞) :
    factorialLIntegral q (ξ.restrict {x}ᶜ) g =
      factorialLIntegral q ξ ({y : Fin q → X | ∀ i, y i ≠ x}.indicator g) := by
  induction q generalizing ξ with
  | zero => simp [factorialLIntegral_zero]
  | succ q ih =>
    rw [factorialLIntegral_succ, factorialLIntegral_succ,
      ← lintegral_indicator (measurableSet_singleton x).compl]
    refine lintegral_congr fun z ↦ ?_; by_cases hzx : z = x
    · subst hzx; rw [indicator_of_notMem (by simp : z ∉ ({z}ᶜ : Set X))]
      have hzero : (fun y : Fin q → X ↦
          {w : Fin (q + 1) → X | ∀ j, w j ≠ z}.indicator g (Fin.cons z y)) = fun _ ↦ 0 := by
        ext y; exact indicator_of_notMem
          (fun h ↦ (mem_ofPred_eq.mp h) 0 (by simp : (Fin.cons z y : Fin (q + 1) → X) 0 = z)) g
      change 0 = factorialLIntegral q (ξ.restrict {z}ᶜ) _
      rw [hzero, factorialLIntegral_zero_fun']
    · rw [indicator_of_mem (mem_compl_singleton_iff.mpr hzx),
        Measure.restrict_comm (measurableSet_singleton z).compl,
        ih (ξ.restrict {z}ᶜ) (fun y ↦ g (Fin.cons z y))]
      congr 1; ext y
      have hiff : (∀ i : Fin q, y i ≠ x) ↔
          ∀ j : Fin (q + 1), (Fin.cons z y : Fin (q + 1) → X) j ≠ x :=
        ⟨fun hy j ↦ Fin.cases hzx hy j, fun hj i ↦ hj i.succ⟩
      by_cases hy : ∀ i : Fin q, y i ≠ x
      · rw [indicator_of_mem hy, indicator_of_mem (hiff.mp hy)]
      · rw [indicator_of_notMem hy, indicator_of_notMem (mt hiff.mpr hy)]

private lemma injective_finCons_iff' {X : Type*} {q : ℕ} {x : X} {y : Fin q → X} :
    Function.Injective (Fin.cons x y : Fin (q + 1) → X) ↔
      (∀ i : Fin q, y i ≠ x) ∧ Function.Injective y := by
  refine ⟨fun hinj ↦ ⟨fun i hi ↦ Fin.succ_ne_zero i (hinj (by simpa using hi)),
    fun i j hij ↦ Fin.succ_injective _ (hinj (by simpa using hij))⟩, ?_⟩
  rintro ⟨hne, hinj⟩ a b hab; induction a using Fin.cases with
  | zero => induction b using Fin.cases with
    | zero => rfl | succ j => exact False.elim (hne j (by simpa using hab.symm))
  | succ i => induction b using Fin.cases with
    | zero => exact False.elim (hne i (by simpa using hab))
    | succ j => exact congrArg Fin.succ (hinj (by simpa using hab))

private lemma indicator_injective_finCons' {X : Type*} {q : ℕ} (x : X) (y : Fin q → X)
    (f : (Fin (q + 1) → X) → ℝ≥0∞) :
    ({y' : Fin q → X | Function.Injective y'}.indicator
      ({y'' : Fin q → X | ∀ i, y'' i ≠ x}.indicator (fun y'' ↦ f (Fin.cons x y''))) y) =
      {z : Fin (q + 1) → X | Function.Injective z}.indicator f (Fin.cons x y) := by
  by_cases h : Function.Injective (Fin.cons x y : Fin (q + 1) → X)
  · obtain ⟨hx, hy⟩ := injective_finCons_iff'.mp h
    rw [indicator_of_mem hy, indicator_of_mem hx, indicator_of_mem h]
  · conv_rhs => rw [indicator_of_notMem h]
    rw [injective_finCons_iff', not_and_or] at h; rcases h with hx | hy
    · by_cases hy' : Function.Injective y
      · rw [indicator_of_mem hy', indicator_of_notMem hx]
      · rw [indicator_of_notMem hy']
    · rw [indicator_of_notMem hy]

private lemma factorialLIntegral_eq_iteratedLIntegral_injective' {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (q : ℕ) (ξ : Measure X) (f : (Fin q → X) → ℝ≥0∞) :
    factorialLIntegral q ξ f =
      iteratedLIntegral' q ξ ({y : Fin q → X | Function.Injective y}.indicator f) := by
  induction q generalizing ξ with
  | zero => have hinj : Function.Injective (Fin.elim0 : Fin 0 → X) := fun a ↦ Fin.elim0 a
            simp [iteratedLIntegral', hinj]
  | succ q ih =>
    rw [factorialLIntegral_succ]; dsimp [iteratedLIntegral']; refine lintegral_congr fun x ↦ ?_
    rw [factorialLIntegral_restrict_compl_singleton', ih]
    congr 1; ext y; exact indicator_injective_finCons' x y f

private lemma measurableSet_injective_fin' {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (q : ℕ) : MeasurableSet {y : Fin q → X | Function.Injective y} := by
  have heq : {y : Fin q → X | Function.Injective y} =
      ⋂ i : Fin q, ⋂ j : Fin q, if i = j then univ else {y : Fin q → X | y i ≠ y j} := by
    ext y; simp only [mem_ofPred_eq, mem_iInter]; refine ⟨fun hinj i j ↦ ?_, fun h i j hij ↦ ?_⟩
    · by_cases heij : i = j
      · simp only [heij, ↓reduceIte, mem_univ]
      · simp only [heij, ↓reduceIte, mem_ofPred_eq]; exact fun hy ↦ heij (hinj hy)
    · by_contra hne; have hmem := h i j
      simp only [hne, ↓reduceIte, mem_ofPred_eq] at hmem; exact hmem hij
  rw [heq]; refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

private lemma measurable_finCons' {X : Type*} [MeasurableSpace X] (q : ℕ) :
    Measurable fun p : X × (Fin q → X) ↦ (Fin.cons p.1 p.2 : Fin (q + 1) → X) :=
  measurable_pi_iff.mpr
    (Fin.cases measurable_fst fun i ↦ (measurable_pi_apply i).comp measurable_snd)

private lemma lintegral_factorialLIntegral_param
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableEq X]
    {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}
    [SigmaFinite Λ] [NullSingletonClass Λ] (hp : IsPoissonRandomMeasure P N Λ)
    (q : ℕ) {G : (Fin q → X) → Measure X → ℝ≥0∞}
    (hG : Measurable fun p : (Fin q → X) × Measure X ↦ G p.1 p.2) :
    ∫⁻ ω, factorialLIntegral q (N ω) (fun y ↦ G y (N ω)) ∂P =
      ∫⁻ y, ∫⁻ ω, G y (N ω + ∑ i : Fin q, Measure.dirac (y i)) ∂P
        ∂(Measure.pi fun _ : Fin q ↦ Λ) := by
  let := hp.isProbabilityMeasure
  induction q with
  | zero => rw [Measure.pi_of_empty (fun _ : Fin 0 ↦ Λ) Fin.elim0]; simp [factorialLIntegral_zero]
  | succ q ih =>
    let finj : Measure X × (Fin (q + 1) → X) → ℝ≥0∞ :=
      fun s ↦ {z : Fin (q + 1) → X | Function.Injective z}.indicator (fun z ↦ G z s.1) s.2
    have hfinj : Measurable finj := by
      have heq : finj = {s : Measure X × (Fin (q + 1) → X) | Function.Injective s.2}.indicator
          (fun s ↦ G s.2 s.1) := by
        ext ⟨μ, z⟩; by_cases hz : Function.Injective z <;> simp [finj, hz]
      rw [heq]; exact (hG.comp (measurable_snd.prodMk measurable_fst)).indicator
        ((measurableSet_injective_fin' (q + 1)).preimage measurable_snd)
    let hparam : (Measure X × X) × (Fin q → X) → ℝ≥0∞ := fun s ↦ finj (s.1.1, Fin.cons s.1.2 s.2)
    have hhparam : Measurable hparam := hfinj.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_finCons' q).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    let g : X × Measure X → ℝ≥0∞ := fun p ↦ iteratedTruncParam' Λ q hparam ((p.2, p.1), p.2)
    have hg : Measurable g := (measurable_iteratedTruncParam' Λ q hhparam).comp
      ((measurable_snd.prodMk measurable_fst).prodMk measurable_snd)
    have hae_fin := ae_disjointed_spanningSets_lt_top' hp
    have hinner_eq (μ : Measure X) (x : X) (hμ : ∀ n, μ (disjointed (spanningSets Λ) n) < ∞) :
        g (x, μ) = factorialLIntegral q (μ.restrict {x}ᶜ) (fun y ↦ G (Fin.cons x y) μ) := by
      dsimp only [g]; rw [iteratedTruncParam'_eq_of_lt_top Λ q hparam (μ, x) μ hμ,
        factorialLIntegral_restrict_compl_singleton',
        factorialLIntegral_eq_iteratedLIntegral_injective']
      congr 1; ext y; exact (indicator_injective_finCons' x y (fun z ↦ G z μ)).symm
    have hlhs : (∫⁻ ω, factorialLIntegral (q + 1) (N ω) (fun z ↦ G z (N ω)) ∂P) =
        ∫⁻ ω, ∫⁻ x, g (x, N ω) ∂N ω ∂P := by
      refine lintegral_congr_ae (hae_fin.mono fun ω hω ↦ ?_)
      dsimp only; rw [factorialLIntegral_succ]
      exact lintegral_congr fun x ↦ (hinner_eq (N ω) x hω).symm
    rw [hlhs, hp.lintegral_mecke hg]
    have hrhs (x : X) : (∫⁻ ω, g (x, N ω + Measure.dirac x) ∂P) =
        ∫⁻ y, ∫⁻ ω, G (Fin.cons x y)
          (N ω + ∑ j : Fin (q + 1), Measure.dirac (Fin.cons x y j)) ∂P
          ∂Measure.pi (fun _ : Fin q ↦ Λ) := by
      have hNx_zero : ∀ᵐ ω ∂P, N ω {x} = 0 := by
        have hint0 : ∫⁻ ω, N ω {x} ∂P = 0 := by
          rw [← Measure.bind_apply (measurableSet_singleton x) hp.measurable.aemeasurable,
            hp.bind_eq, measure_singleton]
        exact (lintegral_eq_zero_iff
          ((Measure.measurable_coe (measurableSet_singleton x)).comp hp.measurable)).mp hint0
      have hae_add : (fun ω ↦ g (x, N ω + Measure.dirac x)) =ᵐ[P] fun ω ↦
          factorialLIntegral q (N ω) (fun y ↦ G (Fin.cons x y) (N ω + Measure.dirac x)) := by
        filter_upwards [hae_fin, hNx_zero] with ω hω hωx
        have hfin_add (n : ℕ) : (N ω + Measure.dirac x) (disjointed (spanningSets Λ) n) < ∞ := by
          rw [add_apply]
          exact ENNReal.add_lt_top.mpr ⟨hω n, (measure_mono (subset_univ _)).trans_lt (by simp)⟩
        rw [hinner_eq (N ω + Measure.dirac x) x hfin_add, Measure.restrict_add]
        have hdirac_zero : (Measure.dirac x).restrict {x}ᶜ = 0 := by
          ext A hA; rw [Measure.restrict_apply hA,
            Measure.dirac_apply' _ (hA.inter (measurableSet_singleton x).compl)]; simp
        have hrestrict_self : (N ω).restrict {x}ᶜ = N ω := by
          ext A hA; rw [Measure.restrict_apply hA, ← Set.sdiff_eq]
          have hsplit := (measure_inter_add_sdiff A (measurableSet_singleton x) (μ := N ω)).symm
          have hnull : N ω (A ∩ {x}) = 0 :=
            nonpos_iff_eq_zero.mp ((measure_mono inter_subset_right).trans_eq hωx)
          rw [hnull, zero_add] at hsplit; exact hsplit.symm
        rw [hdirac_zero, add_zero, hrestrict_self]
      have hm_slice : Measurable fun p : (Fin q → X) × Measure X ↦
          G (Fin.cons x p.1) (p.2 + Measure.dirac x) :=
        hG.comp (((measurable_finCons' q).comp (measurable_const.prodMk measurable_fst)).prodMk
          (measurable_snd.add measurable_const))
      rw [lintegral_congr_ae hae_add,
        ih (G := fun y ν ↦ G (Fin.cons x y) (ν + Measure.dirac x)) hm_slice]
      refine lintegral_congr fun y ↦ lintegral_congr fun ω ↦ ?_
      rw [add_right_comm (N ω) _ _, add_assoc]; congr 2; rw [Fin.sum_univ_succ]; simp
    simp_rw [hrhs]
    have hm_G : Measurable fun p : X × (Fin q → X) ↦ ∫⁻ ω, G (Fin.cons p.1 p.2)
          (N ω + ∑ j : Fin (q + 1), Measure.dirac (Fin.cons p.1 p.2 j)) ∂P := by
      have hm_dirsum : Measurable fun z : Fin (q + 1) → X ↦
          ∑ j : Fin (q + 1), Measure.dirac (z j) :=
        Finset.measurable_sum _ fun j _ ↦ Measure.measurable_dirac.comp (measurable_pi_apply j)
      exact (hG.comp (((measurable_finCons' q).comp measurable_fst).prodMk
        ((hp.measurable.comp measurable_snd).add
          (hm_dirsum.comp ((measurable_finCons' q).comp measurable_fst))))).lintegral_prod_right'
    have hmp :=
      ((measurePreserving_piFinSuccAbove (fun _ : Fin (q + 1) ↦ Λ) 0).symm).lintegral_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) ↦ X) 0).symm.measurableEmbedding
      (fun z : Fin (q + 1) → X ↦ ∫⁻ ω, G z (N ω + ∑ j : Fin (q + 1), Measure.dirac (z j)) ∂P)
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
      Fin.insertNth_zero] at hmp
    rw [← lintegral_prod _ hm_G.aemeasurable, ← hmp]; rfl

private lemma factorialTwo_eq_tsum {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} (hsf : SigmaFinite μ) (hInt : μ.IsIntegerValued) {K : Set X}
    (hKm : MeasurableSet K) :
    factorialLIntegral 2 μ (fun y ↦ K.indicator 1 (y 0) * K.indicator 1 (y 1)) =
        ∑' z : μ.positiveSingletons, μ {(z : X)} * (K.indicator 1 (z : X) * μ (K ∩ {(z : X)}ᶜ)) ∧
      μ K = ∑' z : μ.positiveSingletons, μ {(z : X)} * K.indicator 1 (z : X) ∧
      (μ K) ^ 2 = ∑' z : μ.positiveSingletons, μ {(z : X)} * (K.indicator 1 (z : X) * μ K) := by
  have : SigmaFinite μ := hsf
  have hsum_dirac (g : X → ℝ≥0∞) :
      ∫⁻ x, g x ∂μ = ∑' z : μ.positiveSingletons, μ {(z : X)} * g (z : X) := by
    conv_lhs => rw [hInt.eq_sum_smul_dirac]
    rw [lintegral_sum_measure]; simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have hF2_eq : factorialLIntegral 2 μ (fun y ↦ K.indicator 1 (y 0) * K.indicator 1 (y 1)) =
      ∫⁻ x, K.indicator (fun x ↦ μ (K ∩ {x}ᶜ)) x ∂μ := by
    rw [factorialLIntegral_two]; refine lintegral_congr fun x ↦ ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; by_cases hx : x ∈ K
    · simp only [hx, indicator_of_mem, Pi.one_apply, one_mul]
      rw [lintegral_indicator_one hKm, Measure.restrict_apply hKm, inter_comm]
    · simp [hx]
  refine ⟨?_, ?_, ?_⟩
  · rw [hF2_eq, hsum_dirac]; refine tsum_congr fun z ↦ ?_; by_cases hz : (z : X) ∈ K <;> simp [hz]
  · rw [← lintegral_indicator_one hKm, hsum_dirac]
  · rw [sq, ← setLIntegral_const (μ := μ) K (μ K), ← lintegral_indicator hKm, hsum_dirac]
    refine tsum_congr fun z ↦ ?_; by_cases hz : (z : X) ∈ K <;> simp [hz]

private lemma factorialTwo_term_le {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Measure X} (hInt : μ.IsIntegerValued) {K : Set X} (hfin : μ K < ∞) (x : X) (hx : x ∈ K) :
    μ {x} * (K.indicator 1 x * μ (K ∩ {x}ᶜ)) + μ {x} * K.indicator 1 x ≤
      μ {x} * (K.indicator 1 x * μ K) := by
  have hsplit := (measure_inter_add_sdiff K (measurableSet_singleton x) (μ := μ)).symm
  rw [inter_eq_right.mpr (singleton_subset_iff.mpr hx), Set.sdiff_eq] at hsplit
  simp only [hx, indicator_of_mem, Pi.one_apply, one_mul, mul_one]
  rw [hsplit, mul_add, add_comm (μ {x} * μ {x})]
  obtain ⟨m, hm⟩ := hInt.exists_eq_natCast (measurableSet_singleton x)
    ((measure_mono (singleton_subset_iff.mpr hx)).trans_lt hfin)
  have hm_sq : m ≤ m ^ 2 := by
    cases m with | zero => simp | succ r => have : 1 ≤ r + 1 := Nat.succ_pos r; nlinarith
  exact add_le_add le_rfl (by rw [hm, ← sq]; exact_mod_cast hm_sq)

private lemma factorialTwo_add_apply_le_sq {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} (hsf : SigmaFinite μ) (hInt : μ.IsIntegerValued) {K : Set X}
    (hKm : MeasurableSet K) (hfin : μ K < ∞) :
    factorialLIntegral 2 μ (fun y ↦ K.indicator 1 (y 0) * K.indicator 1 (y 1)) + μ K ≤ (μ K) ^ 2 ∧
      ∀ x ∈ K, 2 ≤ μ {x} →
        factorialLIntegral 2 μ (fun y ↦ K.indicator 1 (y 0) * K.indicator 1 (y 1)) + μ K + 2 ≤
          (μ K) ^ 2 := by
  classical
  obtain ⟨hF2, hK, hK2⟩ := factorialTwo_eq_tsum hsf hInt hKm
  refine ⟨?_, fun x hxK hx2 ↦ ?_⟩
  · conv_lhs => rw [hF2, hK, ← _root_.tsum_add]
    rw [hK2]
    refine _root_.tsum_le_tsum fun z ↦ ?_
    by_cases hz : (z : X) ∈ K
    · exact factorialTwo_term_le hInt hfin (z : X) hz
    · simp [hz]
  · obtain ⟨n, hn⟩ := hInt.exists_eq_natCast (measurableSet_singleton x)
      ((measure_mono (singleton_subset_iff.mpr hxK)).trans_lt hfin)
    have hn2 : 2 ≤ n := by rw [hn] at hx2; exact_mod_cast hx2
    have hx_pos : x ∈ μ.positiveSingletons := by
      rw [Measure.mem_positiveSingletons_iff, hn]; exact_mod_cast (by omega : n ≠ 0)
    let x₀ : μ.positiveSingletons := ⟨x, hx_pos⟩
    have hterm (z : μ.positiveSingletons) :
        μ {(z : X)} * (K.indicator 1 (z : X) * μ (K ∩ {(z : X)}ᶜ)) +
          μ {(z : X)} * K.indicator 1 (z : X) + (if z = x₀ then 2 else 0) ≤
          μ {(z : X)} * (K.indicator 1 (z : X) * μ K) := by
      by_cases hz : (z : X) ∈ K
      · by_cases hzx : z = x₀
        · subst hzx; have hx₀ : (x₀ : X) = x := rfl
          have hsplit := (measure_inter_add_sdiff K (measurableSet_singleton x) (μ := μ)).symm
          rw [inter_eq_right.mpr (singleton_subset_iff.mpr hxK), Set.sdiff_eq] at hsplit
          simp only [hx₀, hxK, indicator_of_mem, Pi.one_apply, one_mul, mul_one, ↓reduceIte]
          rw [hsplit, mul_add, add_comm (μ {x} * μ {x})]
          have hsq : μ {x} + 2 ≤ μ {x} * μ {x} := by
            rw [hn]; exact_mod_cast (by nlinarith : n + 2 ≤ n * n)
          calc μ {x} * μ (K ∩ {x}ᶜ) + μ {x} + 2
              = μ {x} * μ (K ∩ {x}ᶜ) + (μ {x} + 2) := add_assoc _ _ _
            _ ≤ μ {x} * μ (K ∩ {x}ᶜ) + μ {x} * μ {x} := add_le_add le_rfl hsq
        · simp only [hzx, ↓reduceIte, add_zero]; exact factorialTwo_term_le hInt hfin (z : X) hz
      · have hzx : z ≠ x₀ := fun h ↦ hz (h ▸ hxK); simp [hz, hzx]
    have hsum_all := _root_.tsum_le_tsum hterm
    rw [_root_.tsum_add, _root_.tsum_add, tsum_ite_eq x₀ (fun _ ↦ (2 : ℝ≥0∞)),
      ← hF2, ← hK, ← hK2] at hsum_all
    exact hsum_all

/-- **Almost-sure simplicity of Poisson random measures.** On `EuclideanSpace ℝ (Fin 2)`, every
Poisson random measure with locally finite atomless intensity has at most unit singleton mass
almost surely. -/
theorem IsPoissonRandomMeasure.ae_isSimple {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Λ : Measure (EuclideanSpace ℝ (Fin 2))} [IsFiniteMeasureOnCompacts Λ]
    [NullSingletonClass Λ] (hp : IsPoissonRandomMeasure P N Λ) :
    ∀ᵐ ω ∂P, ∀ x : EuclideanSpace ℝ (Fin 2), N ω {x} ≤ 1 := by
  let := hp.isProbabilityMeasure
  have hpiece (k : ℕ) :
      ∀ᵐ ω ∂P, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) k, N ω {x} ≤ 1 := by
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 k
    have hKm : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
    have hKfin : Λ K < ∞ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (k : ℝ)).measure_lt_top
    let f2 : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞ :=
      fun y ↦ K.indicator 1 (y 0) * K.indicator 1 (y 1)
    have hf2 : Measurable f2 := ((measurable_one.indicator hKm).comp (measurable_pi_apply 0)).mul
      ((measurable_one.indicator hKm).comp (measurable_pi_apply 1))
    let f2inj : Unit × (Fin 2 → EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞ :=
      fun s ↦ {y : Fin 2 → EuclideanSpace ℝ (Fin 2) | Function.Injective y}.indicator f2 s.2
    let F2_meas : Ω → ℝ≥0∞ := fun ω ↦ iteratedTruncParam' Λ 2 f2inj ((), N ω)
    have hF2_meas : Measurable F2_meas := (measurable_iteratedTruncParam' Λ 2
      ((hf2.indicator (measurableSet_injective_fin' 2)).comp measurable_snd)).comp
      (measurable_const.prodMk hp.measurable)
    have hF2_ae : (fun ω ↦ factorialLIntegral 2 (N ω) f2) =ᵐ[P] F2_meas := by
      filter_upwards [ae_disjointed_spanningSets_lt_top' hp] with ω hω
      rw [factorialLIntegral_eq_iteratedLIntegral_injective']
      exact (iteratedTruncParam'_eq_of_lt_top Λ 2 f2inj () (N ω) hω).symm
    have hEF2 : ∫⁻ ω, F2_meas ω ∂P = (Λ K) ^ 2 := by
      rw [← lintegral_congr_ae hF2_ae, hp.lintegral_factorialLIntegral 2 hf2]
      have hmp :=
        ((measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ Λ) 0).symm).lintegral_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))
          0).symm.measurableEmbedding f2
      have hmp' : (∫⁻ a : EuclideanSpace ℝ (Fin 2) × (Fin 1 → EuclideanSpace ℝ (Fin 2)),
          K.indicator 1 a.1 * K.indicator 1 (a.2 0) ∂Λ.prod (Measure.pi fun _ ↦ Λ)) =
          ∫⁻ z : Fin 2 → EuclideanSpace ℝ (Fin 2), f2 z ∂Measure.pi fun _ ↦ Λ := by
        simpa [f2, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
          Fin.insertNth_zero] using hmp
      have hm_prod : Measurable fun a :
          EuclideanSpace ℝ (Fin 2) × (Fin 1 → EuclideanSpace ℝ (Fin 2)) ↦
          K.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) a.1 * K.indicator 1 (a.2 0) :=
        ((measurable_one.indicator hKm).comp measurable_fst).mul
          ((measurable_one.indicator hKm).comp ((measurable_pi_apply 0).comp measurable_snd))
      rw [← hmp', lintegral_prod _ hm_prod.aemeasurable]
      have hinner (x : EuclideanSpace ℝ (Fin 2)) :
          (∫⁻ y : Fin 1 → EuclideanSpace ℝ (Fin 2), K.indicator 1 x * K.indicator 1 (y 0)
            ∂Measure.pi fun _ ↦ Λ) = K.indicator 1 x * Λ K := by
        have hm1 : Measurable fun y : Fin 1 → EuclideanSpace ℝ (Fin 2) ↦
            K.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (y 0) :=
          (measurable_one.indicator hKm).comp (measurable_pi_apply (0 : Fin 1))
        rw [lintegral_const_mul _ hm1]
        have hfu : (∫⁻ y : Fin 1 → EuclideanSpace ℝ (Fin 2), K.indicator 1 (y 0)
            ∂Measure.pi (fun _ ↦ Λ)) = ∫⁻ z : EuclideanSpace ℝ (Fin 2), K.indicator 1 z ∂Λ := by
          have h1 := (measurePreserving_funUnique Λ (Fin 1)).lintegral_comp
            (measurable_one.indicator hKm)
          exact h1.trans (lintegral_congr fun _ ↦ rfl)
        rw [hfu, lintegral_indicator_one hKm]
      simp_rw [hinner]; rw [lintegral_mul_const _ (measurable_one.indicator hKm),
        lintegral_indicator_one hKm, sq]
    have hEK2 : ∫⁻ ω, (N ω K) ^ 2 ∂P = Λ K + (Λ K) ^ 2 := by
      have h := hp.lintegral_sq_lintegral (measurable_one.indicator hKm)
      have hsq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          K.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) x ^ 2) = K.indicator 1 := by
        ext x; by_cases hx : x ∈ K <;> simp [hx]
      have hlhs : (∫⁻ ω, (∫⁻ x, K.indicator 1 x ∂N ω) ^ 2 ∂P) = ∫⁻ ω, (N ω K) ^ 2 ∂P := by
        refine lintegral_congr fun ω ↦ ?_; rw [lintegral_indicator_one hKm]
      have hrhs : (∫⁻ x, K.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) x ^ 2 ∂Λ) +
          (∫⁻ x, K.indicator 1 x ∂Λ) ^ 2 = Λ K + (Λ K) ^ 2 := by
        rw [hsq, lintegral_indicator_one hKm]
      rw [hlhs, hrhs] at h; exact h
    have hEK : ∫⁻ ω, N ω K ∂P = Λ K := by
      have h := hp.lintegral_lintegral_eq (measurable_one.indicator hKm)
      have hlhs : (∫⁻ ω, ∫⁻ x, K.indicator 1 x ∂N ω ∂P) = ∫⁻ ω, N ω K ∂P := by
        refine lintegral_congr fun ω ↦ ?_; rw [lintegral_indicator_one hKm]
      rw [hlhs, lintegral_indicator_one hKm] at h; exact h
    have hK_meas : Measurable fun ω ↦ N ω K := (Measure.measurable_coe hKm).comp hp.measurable
    have hle_ae : (fun ω ↦ F2_meas ω + N ω K) ≤ᵐ[P] fun ω ↦ (N ω K) ^ 2 := by
      filter_upwards [hF2_ae, hp.ae_lt_top hKm hKfin, hp.ae_isIntegerValued,
        hp.ae_sigmaFinite] with ω hFω hfin hInt hsf
      exact hFω ▸ (factorialTwo_add_apply_le_sq hsf hInt hKm hfin).1
    have hsub_zero : ∫⁻ ω, ((N ω K) ^ 2 - (F2_meas ω + N ω K)) ∂P = 0 := by
      have hfin_sum : ∫⁻ ω, (F2_meas ω + N ω K) ∂P ≠ ∞ := by
        rw [lintegral_add_right _ hK_meas, hEF2, hEK]
        exact (ENNReal.add_lt_top.mpr ⟨ENNReal.pow_lt_top hKfin, hKfin⟩).ne
      change ∫⁻ ω, ((N ω K) ^ 2 - (F2_meas + fun ω ↦ N ω K) ω) ∂P = 0
      rw [lintegral_sub (hF2_meas.add hK_meas) hfin_sum hle_ae,
        show (∫⁻ a, (F2_meas + fun ω ↦ N ω K) a ∂P) = ∫⁻ ω, (F2_meas ω + N ω K) ∂P from rfl,
        lintegral_add_right _ hK_meas, hEF2, hEK, hEK2, add_comm (Λ K), tsub_self]
    have hae_diff0 : ∀ᵐ ω ∂P, (N ω K) ^ 2 - (F2_meas ω + N ω K) = 0 :=
      (lintegral_eq_zero_iff ((hK_meas.pow_const 2).sub (hF2_meas.add hK_meas))).mp hsub_zero
    filter_upwards [hF2_ae, hp.ae_lt_top hKm hKfin, hp.ae_isIntegerValued, hp.ae_sigmaFinite,
      hae_diff0] with ω hFω hfin hInt hsf hdiff x hxK
    by_contra hgt
    obtain ⟨n, hn⟩ := hInt.exists_eq_natCast (measurableSet_singleton x)
      ((measure_mono (singleton_subset_iff.mpr hxK)).trans_lt hfin)
    have hn2 : 2 ≤ n := by
      by_contra hnlt; exact hgt (by rw [hn]; exact_mod_cast (Nat.lt_succ_iff.mp (not_le.mp hnlt)))
    have hdet := (factorialTwo_add_apply_le_sq hsf hInt hKm hfin).2 x hxK
      (by rw [hn]; exact_mod_cast hn2)
    rw [hFω] at hdet
    have hle_a : (N ω K) ^ 2 ≤ F2_meas ω + N ω K := tsub_eq_zero_iff_le.mp hdiff
    have hb_ne_top : F2_meas ω + N ω K ≠ ∞ :=
      (lt_of_le_of_lt (hFω ▸ (factorialTwo_add_apply_le_sq hsf hInt hKm hfin).1)
        (ENNReal.pow_lt_top hfin)).ne
    have hbad : F2_meas ω + N ω K + 2 ≤ F2_meas ω + N ω K + 0 :=
      (hdet.trans hle_a).trans_eq (add_zero _).symm
    have h20 : (2 : ℝ≥0∞) ≤ 0 := (ENNReal.add_le_add_iff_left hb_ne_top).mp hbad
    exact absurd h20 (by norm_num)
  filter_upwards [ae_all_iff.mpr hpiece] with ω hω x
  exact hω ⌈‖x‖⌉₊ x (by rw [Metric.mem_closedBall, dist_zero_right]; exact Nat.le_ceil ‖x‖)

private lemma factorialLIntegral_indicator_all_mem {X : Type*} [MeasurableSpace X]
    {T : Set X} (hT : MeasurableSet T) :
    ∀ (q : ℕ) (μ : Measure X) (f : (Fin q → X) → ℝ≥0∞), μ Tᶜ = 0 →
      factorialLIntegral q μ f = factorialLIntegral q μ ({y : Fin q → X | ∀ i, y i ∈ T}.indicator f)
  | 0, μ, f, _ => by simp [factorialLIntegral_zero]
  | q + 1, μ, f, hμ => by
      rw [factorialLIntegral_succ, factorialLIntegral_succ]; refine lintegral_congr_ae ?_
      filter_upwards [ae_iff.mpr hμ] with x hx
      have hμx : (μ.restrict {x}ᶜ) Tᶜ = 0 :=
        nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le {x}ᶜ Tᶜ).trans_eq hμ)
      rw [factorialLIntegral_indicator_all_mem hT q (μ.restrict {x}ᶜ)
        (fun y ↦ f (Fin.cons x y)) hμx]
      congr 1; ext y
      have hiff : (∀ j : Fin q, y j ∈ T) ↔
          ∀ i : Fin (q + 1), (Fin.cons x y : Fin (q + 1) → X) i ∈ T := by
        refine ⟨fun hy i ↦ ?_, fun h j ↦ h j.succ⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · simpa using hx
        · simpa using hy j
      by_cases hy : ∀ j : Fin q, y j ∈ T
      · rw [indicator_of_mem hy, indicator_of_mem (hiff.mp hy)]
      · rw [indicator_of_notMem hy, indicator_of_notMem (mt hiff.mpr hy)]

private lemma factorialLIntegral_eq_restrict_of_vanish {X : Type*} [MeasurableSpace X]
    {s : Set X} (hs : MeasurableSet s) :
    ∀ (q : ℕ) (μ : Measure X) (f : (Fin q → X) → ℝ≥0∞),
      (∀ y : Fin q → X, (∃ i, y i ∉ s) → f y = 0) →
        factorialLIntegral q μ f = factorialLIntegral q (μ.restrict s) f
  | 0, μ, f, _ => by simp [factorialLIntegral_zero]
  | q + 1, μ, f, hf => by
      rw [factorialLIntegral_succ, factorialLIntegral_succ, ← lintegral_indicator hs]
      refine lintegral_congr fun x ↦ ?_; by_cases hx : x ∈ s
      · rw [indicator_of_mem hx, factorialLIntegral_eq_restrict_of_vanish hs q (μ.restrict {x}ᶜ)
          (fun y ↦ f (Fin.cons x y))
          (fun y ⟨j, hj⟩ ↦ hf (Fin.cons x y) ⟨j.succ, by simpa using hj⟩),
          Measure.restrict_comm hs]
      · rw [indicator_of_notMem hx]
        have hzero : (fun y : Fin q → X ↦ f (Fin.cons x y)) = fun _ ↦ 0 := by
          ext y; exact hf (Fin.cons x y) ⟨0, by simpa using hx⟩
        rw [hzero, factorialLIntegral_zero_fun']

end PoissonTools

/-! ### 2. Point-Process Sniping Counts, `cCoeff`, and Inclusion–Exclusion -/

section PoissonSniping

/-- The set of points in `μ.support` that snipe the origin (`0`) relative to `μ`. -/
def snipeOriginSet (μ : Measure (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x ∈ μ.support ∧ x ≠ 0 ∧ ∀ y ∈ μ.support, y ≠ x → ‖x‖ < dist x y}

theorem snipeOriginSet_def (μ : Measure (EuclideanSpace ℝ (Fin 2))) : snipeOriginSet μ =
    {x | x ∈ μ.support ∧ x ≠ 0 ∧ ∀ y ∈ μ.support, y ≠ x → ‖x‖ < dist x y} := rfl

@[simp, grind =] theorem mem_snipeOriginSet_iff (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : x ∈ snipeOriginSet μ ↔
      x ∈ μ.support ∧ x ≠ 0 ∧ ∀ y ∈ μ.support, y ≠ x → ‖x‖ < dist x y := Iff.rfl

theorem snipeOriginSet_finite_and_ncard_le_five (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    (snipeOriginSet μ).Finite ∧ (snipeOriginSet μ).ncard ≤ 5 := by
  have hfin : (snipeOriginSet μ).Finite := by
    by_contra hinf
    have : Infinite (snipeOriginSet μ) := Set.Infinite.to_subtype hinf
    let emb : Fin 6 ↪ snipeOriginSet μ :=
      ⟨fun i ↦ Infinite.natEmbedding (snipeOriginSet μ) i.1, fun a b h ↦
        Fin.ext ((Infinite.natEmbedding (snipeOriginSet μ)).injective h)⟩
    have hr : IsPairwiseSnipingTuple (fun i ↦ (emb i).1) := ⟨fun i ↦ (emb i).2.2.1,
      fun i j hij ↦ (emb i).2.2.2 (emb j).1 (emb j).2.1
        (fun h ↦ hij (emb.injective (Subtype.ext h)).symm)⟩
    exact absurd (card_sniping_le_five hr) (by decide)
  refine ⟨hfin, ?_⟩
  have hcard : hfin.toFinset.card ≤ 5 := by
    by_contra hgt; have h6 : 6 ≤ hfin.toFinset.card := not_le.mp hgt
    let e := hfin.toFinset.equivFin
    let r : Fin 6 → EuclideanSpace ℝ (Fin 2) := fun k ↦ (e.symm ⟨k.1, k.2.trans_le h6⟩).1
    have hr_mem (k : Fin 6) : r k ∈ snipeOriginSet μ :=
      hfin.mem_toFinset.mp (e.symm ⟨k.1, k.2.trans_le h6⟩).2
    have hr_inj : Function.Injective r := fun i j hij ↦
      Fin.ext (congrArg (Fin.val : Fin hfin.toFinset.card → ℕ)
        (e.symm.injective (Subtype.ext hij)))
    exact absurd (card_sniping_le_five ⟨fun k ↦ (hr_mem k).2.1, fun i j hij ↦
      (hr_mem i).2.2 (r j) (hr_mem j).1 (hr_inj.ne hij.symm)⟩) (by decide)
  simpa [Set.ncard_eq_toFinset_card _ hfin] using hcard

theorem snipeOriginSet_finite (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    (snipeOriginSet μ).Finite := (snipeOriginSet_finite_and_ncard_le_five μ).1

theorem ncard_snipeOriginSet_le_five (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    (snipeOriginSet μ).ncard ≤ 5 := (snipeOriginSet_finite_and_ncard_le_five μ).2

/-- The number of points in `μ` that snipe the origin. -/
def snipeCount (μ : Measure (EuclideanSpace ℝ (Fin 2))) : ℕ := (snipeOriginSet μ).ncard

theorem snipeCount_def (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    snipeCount μ = (snipeOriginSet μ).ncard := rfl

theorem snipeCount_le_five (μ : Measure (EuclideanSpace ℝ (Fin 2))) : snipeCount μ ≤ 5 :=
  ncard_snipeOriginSet_le_five μ

theorem snipeCount_eq_zero_iff (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    snipeCount μ = 0 ↔ snipeOriginSet μ = ∅ := by
  rw [snipeCount_def, Set.ncard_eq_zero (snipeOriginSet_finite μ)]

/-- The number of size-`n` subsets of `snipeOriginSet μ`. -/
def snipeSubsetCount (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  (snipeCount μ).choose n

theorem snipeSubsetCount_def (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    snipeSubsetCount n μ = (snipeCount μ).choose n := rfl

theorem snipeSubsetCount_eq_zero_of_six_le {n : ℕ} (hn : 6 ≤ n)
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) : snipeSubsetCount n μ = 0 :=
  Nat.choose_eq_zero_of_lt ((snipeCount_le_five μ).trans_lt hn)

theorem snipeSubsetCount_le_choose_five (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    snipeSubsetCount n μ ≤ (5 : ℕ).choose n :=
  Nat.choose_le_choose n (snipeCount_le_five μ)

theorem indicator_snipeCount_eq_zero_alternating_sum (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    (if snipeCount μ = 0 then (1 : ℝ) else 0) =
      1 + ∑ n ∈ Finset.Icc 1 5, (-1 : ℝ) ^ n * (snipeSubsetCount n μ : ℝ) := by
  have hk5 := snipeCount_le_five μ; set k := snipeCount μ
  have hIcc : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  have hr6 : Finset.range 6 = {0, 1, 2, 3, 4, 5} := by decide
  have heq : 1 + ∑ n ∈ Finset.Icc 1 5, (-1 : ℝ) ^ n * (k.choose n : ℝ) =
      ∑ n ∈ Finset.range 6, (-1 : ℝ) ^ n * (k.choose n : ℝ) := by
    rw [hIcc, hr6]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, pow_zero,
      Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [show (∑ n ∈ Finset.Icc 1 5, (-1 : ℝ) ^ n * (snipeSubsetCount n μ : ℝ)) =
      ∑ n ∈ Finset.Icc 1 5, (-1 : ℝ) ^ n * (k.choose n : ℝ) from rfl, heq]
  have hsum : (∑ n ∈ Finset.range 6, (-1 : ℝ) ^ n * (k.choose n : ℝ)) =
      ∑ n ∈ Finset.range (k + 1), (-1 : ℝ) ^ n * (k.choose n : ℝ) := by
    symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn; simp [Nat.choose_eq_zero_of_lt hn]
  rw [hsum]; rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · simp [hk0]
  · simp only [hkpos.ne', ↓reduceIte]
    have hbin : (∑ n ∈ Finset.range (k + 1), (-1 : ℝ) ^ n * (k.choose n : ℝ)) =
        ((-1 : ℝ) + 1) ^ k := by
      rw [add_pow]; refine Finset.sum_congr rfl fun n _ ↦ ?_; simp [mul_comm]
    rw [hbin, neg_add_cancel, zero_pow hkpos.ne']

/-- Expected number `c_n` of size-`n` sniping subsets in the unit-intensity Poisson process. -/
def cCoeff (n : ℕ) : ℝ :=
  ∫ μ, (snipeSubsetCount n μ : ℝ) ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).poissonLaw

theorem cCoeff_def (n : ℕ) : cCoeff n = ∫ μ, (snipeSubsetCount n μ : ℝ)
    ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).poissonLaw := rfl

/-- Probability `P` that the origin is unscathed in the unit-intensity Poisson process. -/
def unscathedProb : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin 2))).poissonLaw.real {μ | snipeOriginSet μ = ∅}

theorem unscathedProb_def : unscathedProb =
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).poissonLaw.real {μ | snipeOriginSet μ = ∅} := rfl

private def snipeTupleKernel (q : ℕ) :
    (Fin q → EuclideanSpace ℝ (Fin 2)) → Measure (EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞ := fun y μ ↦
  {p : (Fin q → EuclideanSpace ℝ (Fin 2)) × Measure (EuclideanSpace ℝ (Fin 2)) |
    IsPairwiseSnipingTuple p.1 ∧ p.2 ∈ locallyFiniteSet ∧
      locallyFiniteSet.indicator (fun ν ↦ ν (closedBallUnion p.1)) p.2 = (q : ℝ≥0∞)}.indicator
    1 (y, μ)

private lemma measurable_snipeTupleKernel (q : ℕ) :
    Measurable fun p : (Fin q → EuclideanSpace ℝ (Fin 2)) × Measure (EuclideanSpace ℝ (Fin 2)) ↦
      snipeTupleKernel q p.1 p.2 :=
  measurable_one.indicator (((measurableSet_isPairwiseSnipingTuple q).preimage measurable_fst).inter
    ((measurableSet_locallyFiniteSet.preimage measurable_snd).inter
      (measurableSet_eq_fun (measurable_closedBallUnion_eval q) measurable_const)))

private lemma snipeTupleKernel_eq_one_iff {q : ℕ} {y : Fin q → EuclideanSpace ℝ (Fin 2)}
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} (hLF : μ ∈ locallyFiniteSet) :
    snipeTupleKernel q y μ = 1 ↔ IsPairwiseSnipingTuple y ∧ μ (closedBallUnion y) = q := by
  dsimp [snipeTupleKernel]; constructor
  · intro h1; by_contra h
    have hnot : (y, μ) ∉ {p : (Fin q → EuclideanSpace ℝ (Fin 2)) × Measure _ |
        IsPairwiseSnipingTuple p.1 ∧ p.2 ∈ locallyFiniteSet ∧
          locallyFiniteSet.indicator (fun ν ↦ ν (closedBallUnion p.1)) p.2 = (q : ℝ≥0∞)} :=
      fun hm ↦ h ⟨hm.1, by simpa [hLF] using hm.2.2⟩
    rw [indicator_of_notMem hnot] at h1; exact zero_ne_one h1
  · rintro ⟨h1, h2⟩
    have hm : (y, μ) ∈ {p : (Fin q → EuclideanSpace ℝ (Fin 2)) × Measure _ |
        IsPairwiseSnipingTuple p.1 ∧ p.2 ∈ locallyFiniteSet ∧
          locallyFiniteSet.indicator (fun ν ↦ ν (closedBallUnion p.1)) p.2 = (q : ℝ≥0∞)} :=
      ⟨h1, hLF, by simpa [hLF] using h2⟩
    rw [indicator_of_mem hm]; rfl

private lemma factorialLIntegral_snipeTupleKernel_eq (q : ℕ)
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} (hLF : μ ∈ locallyFiniteSet)
    (hInt : μ.IsIntegerValued) (hSimple : ∀ x, μ {x} ≤ 1) :
    factorialLIntegral q μ (fun y ↦ snipeTupleKernel q y μ) =
      ((Nat.factorial q : ℕ) : ℝ≥0∞) * (snipeSubsetCount q μ : ℝ≥0∞) := by
  classical
  have : IsLocallyFiniteMeasure μ := locallyFiniteSet_isLocallyFiniteMeasure hLF
  have hsupp_eq : μ.support = μ.positiveSingletons := hInt.support_eq_positiveSingletons
  have hmass_one : ∀ x ∈ μ.support, μ {x} = 1 := fun x hx ↦
    le_antisymm (hSimple x) (hInt.one_le_apply ((Measure.mem_positiveSingletons_iff μ x).mp
      (hsupp_eq ▸ hx)))
  let s : Finset (EuclideanSpace ℝ (Fin 2)) := (snipeOriginSet_finite μ).toFinset
  have hmem_s (x : EuclideanSpace ℝ (Fin 2)) : x ∈ s ↔ x ∈ snipeOriginSet μ :=
    (snipeOriginSet_finite μ).mem_toFinset
  have hchar (y : Fin q → EuclideanSpace ℝ (Fin 2)) (hy_supp : ∀ i, y i ∈ μ.support) :
      snipeTupleKernel q y μ = 1 ↔ Function.Injective y ∧ ∀ i, y i ∈ s := by
    rw [snipeTupleKernel_eq_one_iff hLF]; constructor
    · rintro ⟨hpair, hvol⟩
      refine ⟨hpair.injective, fun i ↦ (hmem_s (y i)).mpr ⟨hy_supp i, hpair.1 i, fun z hz hzx ↦ ?_⟩⟩
      by_contra hnot
      have hz_cb : z ∈ closedBallUnion y :=
        mem_iUnion.mpr ⟨i, Metric.mem_closedBall.mpr (by rw [dist_comm]; exact not_lt.mp hnot)⟩
      by_cases hzr : z ∈ Set.range y
      · obtain ⟨j, rfl⟩ := hzr; exact hnot (hpair.2 i j (Ne.symm fun h ↦ hzx (congrArg y h)))
      · have hrange_sub : Set.range y ⊆ closedBallUnion y := by
          rintro _ ⟨k, rfl⟩; exact mem_iUnion.mpr ⟨k, Metric.mem_closedBall_self (norm_nonneg _)⟩
        have hrange_eq : μ (Set.range y) = q := by
          have hset : Set.range y = ⋃ k : Fin q, {y k} := by ext w; simp [eq_comm]
          rw [hset, measure_iUnion (fun a b hab ↦ disjoint_singleton.mpr (hpair.injective.ne hab))
            (fun k ↦ measurableSet_singleton (y k))]; simp [hmass_one (y _) (hy_supp _)]
        have hsplit :
            μ (closedBallUnion y) = μ (Set.range y) + μ (closedBallUnion y \ Set.range y) := by
          rw [← measure_union disjoint_sdiff_self_right
              ((measurableSet_closedBallUnion y).diff
                (Set.Finite.measurableSet (Set.finite_range y))),
            Set.union_sdiff_cancel hrange_sub]
        rw [hvol, hrange_eq] at hsplit
        have hdiff_null := (ENNReal.add_right_inj (ENNReal.natCast_ne_top q)).mp
          (by simpa [add_zero] using hsplit.symm)
        have h1 : 1 ≤ μ (closedBallUnion y \ Set.range y) :=
          (hmass_one z hz).symm.le.trans (measure_mono (singleton_subset_iff.mpr ⟨hz_cb, hzr⟩))
        rw [hdiff_null] at h1; exact absurd h1 (by norm_num)
    · rintro ⟨hinj, hys⟩
      have hy_snipe (i : Fin q) : y i ∈ snipeOriginSet μ := (hmem_s (y i)).mp (hys i)
      refine ⟨⟨fun i ↦ (hy_snipe i).2.1, fun i j hij ↦
        (hy_snipe i).2.2 (y j) (hy_snipe j).1 (hinj.ne hij.symm)⟩, ?_⟩
      have hdisj_supp : (closedBallUnion y \ Set.range y) ∩ μ.support = ∅ := by
        rw [eq_empty_iff_forall_notMem]; rintro z ⟨⟨hz_cb, hzr⟩, hz_supp⟩
        obtain ⟨i, hi⟩ := mem_iUnion.mp hz_cb
        have hlt := (hy_snipe i).2.2 z hz_supp (fun h ↦ hzr ⟨i, h.symm⟩)
        rw [Metric.mem_closedBall, dist_comm] at hi; exact hlt.not_ge hi
      have hdiff_zero : μ (closedBallUnion y \ Set.range y) = 0 := by
        rw [hInt.eq_sum_smul_dirac, Measure.sum_apply _
          ((measurableSet_closedBallUnion y).diff (Set.Finite.measurableSet (Set.finite_range y)))]
        refine tsum_eq_zero_iff.mpr fun ⟨z, hz_pos⟩ ↦ ?_
        have hnot : z ∉ closedBallUnion y \ Set.range y := fun h ↦
          eq_empty_iff_forall_notMem.mp hdisj_supp z ⟨h, hsupp_eq ▸ hz_pos⟩
        simp [Measure.dirac_apply' _ ((measurableSet_closedBallUnion y).diff
          (Set.Finite.measurableSet (Set.finite_range y))), hnot]
      have hrange_eq : μ (Set.range y) = q := by
        have hset : Set.range y = ⋃ k : Fin q, {y k} := by ext w; simp [eq_comm]
        rw [hset, measure_iUnion (fun a b hab ↦ disjoint_singleton.mpr (hinj.ne hab))
          (fun k ↦ measurableSet_singleton (y k))]; simp [hmass_one (y _) (hy_snipe _).1]
      have hrange_sub : Set.range y ⊆ closedBallUnion y := by
        rintro _ ⟨k, rfl⟩; exact mem_iUnion.mpr ⟨k, Metric.mem_closedBall_self (norm_nonneg _)⟩
      rw [← Set.union_sdiff_cancel hrange_sub, measure_union disjoint_sdiff_self_right
        ((measurableSet_closedBallUnion y).diff (Set.Finite.measurableSet (Set.finite_range y))),
        hrange_eq, hdiff_zero, add_zero]
  let f1 := {y : Fin q → EuclideanSpace ℝ (Fin 2) | ∀ i, y i ∈ μ.support}.indicator
    (fun y ↦ snipeTupleKernel q y μ)
  have hf1_vanish : ∀ y : Fin q → EuclideanSpace ℝ (Fin 2),
      (∃ i, y i ∉ (s : Set _)) → f1 y = 0 := by
    intro y ⟨i, hi⟩; by_cases hy_supp : ∀ j, y j ∈ μ.support
    · rw [show f1 y = snipeTupleKernel q y μ from indicator_of_mem hy_supp _]; by_contra hne
      have h01 : snipeTupleKernel q y μ = 0 ∨ snipeTupleKernel q y μ = 1 := by
        dsimp [snipeTupleKernel]
        by_cases hm : (y, μ) ∈ {p : (Fin q → EuclideanSpace ℝ (Fin 2)) × Measure _ |
            IsPairwiseSnipingTuple p.1 ∧ p.2 ∈ locallyFiniteSet ∧
              locallyFiniteSet.indicator (fun ν ↦ ν (closedBallUnion p.1)) p.2 = (q : ℝ≥0∞)}
        · right; rw [indicator_of_mem hm]; rfl
        · left; rw [indicator_of_notMem hm]
      exact hi (((hchar y hy_supp).mp (h01.resolve_left hne)).2 i)
    · simp [f1, hy_supp]
  have hres_eq : μ.restrict (s : Set (EuclideanSpace ℝ (Fin 2))) = ∑ x ∈ s, Measure.dirac x := by
    ext A hA; rw [Measure.restrict_apply hA, _root_.sum_apply]
    have hinter : A ∩ (s : Set _) = ⋃ x ∈ s, A ∩ {x} := by ext z; simp [and_comm]
    rw [hinter, measure_biUnion_finset (fun x _ y _ hxy ↦ disjoint_left.mpr fun z hz1 hz2 ↦
      hxy (hz1.2.symm ▸ hz2.2)) (fun x _ ↦ hA.inter (measurableSet_singleton x))]
    refine Finset.sum_congr rfl fun x hx ↦ ?_; rw [Measure.dirac_apply' _ hA]
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA, Pi.one_apply, inter_eq_right.mpr (singleton_subset_iff.mpr hxA)]
      exact hmass_one x ((hmem_s x).mp hx).1
    · simp [hxA, inter_singleton_eq_empty.mpr hxA]
  rw [factorialLIntegral_indicator_all_mem Measure.isClosed_support.measurableSet q μ _
      Measure.measure_compl_support,
    factorialLIntegral_eq_restrict_of_vanish (Finset.measurableSet s) q μ f1 hf1_vanish, hres_eq,
    factorialLIntegral_finsetSum_dirac q (x := fun x ↦ x) (Set.injOn_id _) f1]
  have hterm (e : Fin q ↪ {x // x ∈ s}) : f1 (fun k ↦ (e k).1) = 1 := by
    have hsupp : ∀ k, (e k).1 ∈ μ.support := fun k ↦ ((hmem_s _).mp (e k).2).1
    dsimp [f1]; rw [indicator_of_mem hsupp]
    exact (hchar _ hsupp).mpr ⟨fun a b hab ↦ e.injective (Subtype.ext hab), fun k ↦ (e k).2⟩
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin,
    Nat.descFactorial_eq_factorial_mul_choose]
  have hscard : s.card = snipeCount μ := by
    simp [s, snipeCount, Set.ncard_eq_toFinset_card _ (snipeOriginSet_finite μ)]
  rw [hscard, snipeSubsetCount_def, Nat.cast_mul]

private def snipeMeasApprox (q : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ≥0∞ :=
  let hfinj : Measure (EuclideanSpace ℝ (Fin 2)) × (Fin q → EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞ :=
    fun s ↦ {z | Function.Injective z}.indicator (fun z ↦ snipeTupleKernel q z s.1) s.2
  iteratedTruncParam' (volume : Measure (EuclideanSpace ℝ (Fin 2))) q hfinj (μ, μ)

private lemma measurable_snipeMeasApprox (q : ℕ) : Measurable (snipeMeasApprox q) := by
  let hfinj : Measure (EuclideanSpace ℝ (Fin 2)) × (Fin q → EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞ :=
    fun s ↦ {z | Function.Injective z}.indicator (fun z ↦ snipeTupleKernel q z s.1) s.2
  have hhfinj : Measurable hfinj := by
    have heq : hfinj = {s : Measure (EuclideanSpace ℝ (Fin 2)) ×
        (Fin q → EuclideanSpace ℝ (Fin 2)) | Function.Injective s.2}.indicator
        (fun s ↦ snipeTupleKernel q s.2 s.1) := by
      ext ⟨μ, z⟩; by_cases hz : Function.Injective z <;> simp [hfinj, hz]
    rw [heq]; exact ((measurable_snipeTupleKernel q).comp
      (measurable_snd.prodMk measurable_fst)).indicator
      ((measurableSet_injective_fin' q).preimage measurable_snd)
  exact (measurable_iteratedTruncParam' (volume : Measure (EuclideanSpace ℝ (Fin 2))) q hhfinj).comp
    (measurable_id.prodMk measurable_id)

private lemma ae_snipeSubsetCount_eq_approx {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    (hp : IsPoissonRandomMeasure P N volume) (q : ℕ) :
    ∀ᵐ ω ∂P, ((Nat.factorial q : ℕ) : ℝ≥0∞) * (snipeSubsetCount q (N ω) : ℝ≥0∞) =
      snipeMeasApprox q (N ω) := by
  filter_upwards [ae_mem_locallyFiniteSet hp, hp.ae_isIntegerValued,
    IsPoissonRandomMeasure.ae_isSimple hp, ae_disjointed_spanningSets_lt_top' hp] with
    ω hLF hInt hSimple hSpan
  rw [← factorialLIntegral_snipeTupleKernel_eq q hLF hInt hSimple,
    factorialLIntegral_eq_iteratedLIntegral_injective']
  dsimp only [snipeMeasApprox]
  let hfinj : Measure (EuclideanSpace ℝ (Fin 2)) × (Fin q → EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞ :=
    fun s ↦ {z | Function.Injective z}.indicator (fun z ↦ snipeTupleKernel q z s.1) s.2
  have h1 := @iteratedTruncParam'_eq_of_lt_top (EuclideanSpace ℝ (Fin 2))
    (WithLp.measurableSpace 2 _) (volume : Measure (EuclideanSpace ℝ (Fin 2))) _ q _ hfinj
    (N ω) (N ω) hSpan
  exact h1.symm

private lemma integrable_snipeSubsetCount_poissonLaw (n : ℕ) :
    Integrable (fun μ ↦ (snipeSubsetCount n μ : ℝ))
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).poissonLaw := by
  let P := (volume : Measure (EuclideanSpace ℝ (Fin 2))).poissonLaw
  let hp := isPoissonRandomMeasure_poissonLaw (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  let := hp.isProbabilityMeasure
  let F : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ :=
    fun μ ↦ (snipeMeasApprox n μ / (Nat.factorial n : ℝ≥0∞)).toReal
  have hF_meas : Measurable F := ((measurable_snipeMeasApprox n).div_const _).ennreal_toReal
  have hF_ae : (fun μ ↦ (snipeSubsetCount n μ : ℝ)) =ᵐ[P] F := by
    filter_upwards [ae_snipeSubsetCount_eq_approx hp n] with μ hμ
    dsimp [F, id] at hμ ⊢; rw [← hμ, mul_comm, ENNReal.mul_div_cancel_right
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (ENNReal.natCast_ne_top _)]; simp
  refine (Integrable.of_bound hF_meas.aestronglyMeasurable ((5 : ℕ).choose n : ℝ) ?_).congr
    hF_ae.symm
  filter_upwards [hF_ae] with μ hμ
  rw [← hμ, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast snipeSubsetCount_le_choose_five n μ

theorem IsPoissonRandomMeasure.integral_snipeSubsetCount_eq_cCoeff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    (hp : IsPoissonRandomMeasure P N volume) (n : ℕ) :
    ∫ ω, (snipeSubsetCount n (N ω) : ℝ) ∂P = cCoeff n := by
  let := hp.isProbabilityMeasure
  let hp₀ := isPoissonRandomMeasure_poissonLaw (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  let F : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ :=
    fun μ ↦ (snipeMeasApprox n μ / (Nat.factorial n : ℝ≥0∞)).toReal
  have hF_meas : Measurable F := ((measurable_snipeMeasApprox n).div_const _).ennreal_toReal
  have hc_pos : (Nat.factorial n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hc_top : (Nat.factorial n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hF_ae : (fun ω ↦ (snipeSubsetCount n (N ω) : ℝ)) =ᵐ[P] fun ω ↦ F (N ω) := by
    filter_upwards [ae_snipeSubsetCount_eq_approx hp n] with ω hω
    dsimp [F]; rw [← hω, mul_comm, ENNReal.mul_div_cancel_right hc_pos hc_top]; simp
  have hF_law : (fun μ ↦ (snipeSubsetCount n μ : ℝ)) =ᵐ[(volume : Measure _).poissonLaw] F := by
    filter_upwards [ae_snipeSubsetCount_eq_approx hp₀ n] with μ hμ
    dsimp [F, id] at hμ ⊢; rw [← hμ, mul_comm, ENNReal.mul_div_cancel_right hc_pos hc_top]; simp
  rw [integral_congr_ae hF_ae,
    ← integral_map hp.measurable.aemeasurable hF_meas.aestronglyMeasurable,
    hp.map_eq_poissonLaw, cCoeff_def, integral_congr_ae hF_law]

theorem IsPoissonRandomMeasure.measureReal_snipeOriginSet_empty_eq_unscathedProb
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    (hp : IsPoissonRandomMeasure P N volume) :
    P.real {ω | snipeOriginSet (N ω) = ∅} = unscathedProb := by
  let hp₀ := isPoissonRandomMeasure_poissonLaw (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  have hS_meas : MeasurableSet {μ : Measure (EuclideanSpace ℝ (Fin 2)) | snipeMeasApprox 1 μ = 0} :=
    measurableSet_eq_fun (measurable_snipeMeasApprox 1) measurable_const
  have hpre : {ω | snipeOriginSet (N ω) = ∅} =ᵐ[P] (N ⁻¹' {μ | snipeMeasApprox 1 μ = 0}) := by
    filter_upwards [ae_snipeSubsetCount_eq_approx hp 1] with ω hω
    have h1 : (snipeCount (N ω) : ℝ≥0∞) = snipeMeasApprox 1 (N ω) := by
      simpa [snipeSubsetCount_def] using hω
    simp only [mem_ofPred_eq, mem_preimage, ← h1, Nat.cast_eq_zero, snipeCount_eq_zero_iff]
  have hlaw : {μ : Measure (EuclideanSpace ℝ (Fin 2)) | snipeOriginSet μ = ∅} =ᵐ[
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).poissonLaw]
      {μ | snipeMeasApprox 1 μ = 0} := by
    filter_upwards [ae_snipeSubsetCount_eq_approx hp₀ 1] with μ hμ
    have h1 : (snipeCount μ : ℝ≥0∞) = snipeMeasApprox 1 μ := by
      simpa [snipeSubsetCount_def, id] using hμ
    simp only [← h1, Nat.cast_eq_zero, snipeCount_eq_zero_iff]
  rw [measureReal_congr hpre, unscathedProb_def, measureReal_congr hlaw, ← hp.map_eq_poissonLaw,
    Measure.real_def, Measure.real_def, Measure.map_apply hp.measurable hS_meas]

theorem cCoeff_eq_zero_of_six_le {n : ℕ} (hn : 6 ≤ n) : cCoeff n = 0 := by
  simp [cCoeff_def, snipeSubsetCount_eq_zero_of_six_le hn]

/-- **Inclusion–exclusion formula** `P = 1 + ∑_{n=1}^5 (-1)^n c_n`. -/
theorem unscathedProb_eq_one_add_alternating_sum :
    unscathedProb = 1 + ∑ n ∈ Finset.Icc 1 5, (-1 : ℝ) ^ n * cCoeff n := by
  let P := (volume : Measure (EuclideanSpace ℝ (Fin 2))).poissonLaw
  let hp := isPoissonRandomMeasure_poissonLaw (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  let := hp.isProbabilityMeasure
  have hS_meas : MeasurableSet {μ : Measure (EuclideanSpace ℝ (Fin 2)) | snipeMeasApprox 1 μ = 0} :=
    measurableSet_eq_fun (measurable_snipeMeasApprox 1) measurable_const
  have hset_ae : {μ : Measure (EuclideanSpace ℝ (Fin 2)) | snipeOriginSet μ = ∅} =ᵐ[P]
      {μ | snipeMeasApprox 1 μ = 0} := by
    filter_upwards [ae_snipeSubsetCount_eq_approx hp 1] with μ hμ
    have h1 : (snipeCount μ : ℝ≥0∞) = snipeMeasApprox 1 μ := by
      simpa [snipeSubsetCount_def, id] using hμ
    simp only [← h1, Nat.cast_eq_zero, snipeCount_eq_zero_iff]
  have hind_ae : {μ | snipeMeasApprox 1 μ = 0}.indicator
      (1 : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ) =ᵐ[P]
      fun μ ↦ if snipeCount μ = 0 then (1 : ℝ) else 0 := by
    filter_upwards [ae_snipeSubsetCount_eq_approx hp 1] with μ hμ
    have h1 : (snipeCount μ : ℝ≥0∞) = snipeMeasApprox 1 μ := by
      simpa [snipeSubsetCount_def, id] using hμ
    by_cases hc : snipeCount μ = 0 <;> simp [hc, ← h1]
  have hIcc : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  have hi (n : ℕ) : Integrable (fun μ ↦ (-1 : ℝ) ^ n * (snipeSubsetCount n μ : ℝ)) P :=
    (integrable_snipeSubsetCount_poissonLaw n).const_mul ((-1 : ℝ) ^ n)
  have hint_sum : Integrable (fun μ ↦ ∑ n ∈ Finset.Icc 1 5,
      (-1 : ℝ) ^ n * (snipeSubsetCount n μ : ℝ)) P := by
    rw [hIcc]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    exact (hi 1).add ((hi 2).add ((hi 3).add ((hi 4).add (hi 5))))
  calc unscathedProb = P.real {μ | snipeMeasApprox 1 μ = 0} := by
        rw [unscathedProb_def, measureReal_congr hset_ae]
    _ = ∫ μ, {μ | snipeMeasApprox 1 μ = 0}.indicator
          (1 : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ) μ ∂P := (integral_indicator_one hS_meas).symm
    _ = ∫ μ, (if snipeCount μ = 0 then (1 : ℝ) else 0) ∂P := integral_congr_ae hind_ae
    _ = ∫ μ, (1 + ∑ n ∈ Finset.Icc 1 5, (-1 : ℝ) ^ n * (snipeSubsetCount n μ : ℝ)) ∂P :=
        integral_congr_ae (ae_of_all _ indicator_snipeCount_eq_zero_alternating_sum)
    _ = (∫ μ, (1 : ℝ) ∂P) +
        ∫ μ, (∑ n ∈ Finset.Icc 1 5, (-1 : ℝ) ^ n * (snipeSubsetCount n μ : ℝ)) ∂P :=
        integral_add (integrable_const 1) hint_sum
    _ = 1 + ∑ n ∈ Finset.Icc 1 5, (-1 : ℝ) ^ n * cCoeff n := by
        simp only [integral_const, probReal_univ, one_smul]; congr 1
        rw [integral_finsetSum (Finset.Icc 1 5) (fun n _ ↦ hi n)]
        simp [integral_const_mul, cCoeff_def]; rfl

/-- **Integral representation of `cCoeff n`** over `YSet n` for `1 ≤ n`. -/
theorem cCoeff_eq_counterclockwise_integral {n : ℕ} (hn : 1 ≤ n) :
    cCoeff n = (n : ℝ)⁻¹ * ∫ r in YSet n, Real.exp (-sniperDiskVol r) := by
  classical
  let P := (volume : Measure (EuclideanSpace ℝ (Fin 2))).poissonLaw
  let hp := isPoissonRandomMeasure_poissonLaw (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  let := hp.isProbabilityMeasure
  have hofReal : ENNReal.ofReal (cCoeff n) = ∫⁻ μ, (snipeSubsetCount n μ : ℝ≥0∞) ∂P := by
    rw [cCoeff_def, ofReal_integral_eq_lintegral_ofReal (integrable_snipeSubsetCount_poissonLaw n)
      (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]; simp_rw [ENNReal.ofReal_natCast]; rfl
  have hfact_mul : ((Nat.factorial n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (cCoeff n) =
      ∫⁻ μ, factorialLIntegral n μ (fun y ↦ snipeTupleKernel n y μ) ∂P := by
    rw [hofReal, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_locallyFiniteSet hp, hp.ae_isIntegerValued,
      IsPoissonRandomMeasure.ae_isSimple hp] with μ hLF hInt hSimple
    exact (factorialLIntegral_snipeTupleKernel_eq n hLF hInt hSimple).symm
  have hinner (y : Fin n → EuclideanSpace ℝ (Fin 2)) :
      (∫⁻ μ, snipeTupleKernel n y (μ + ∑ i : Fin n, Measure.dirac (y i)) ∂P) =
        {r | IsPairwiseSnipingTuple r}.indicator
          (fun r ↦ ENNReal.ofReal (Real.exp (-sniperDiskVol r))) y := by
    by_cases hy : IsPairwiseSnipingTuple y
    · simp only [mem_ofPred_eq, hy, indicator_of_mem]
      have hae_eq : (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦
          snipeTupleKernel n y (μ + ∑ i : Fin n, Measure.dirac (y i))) =ᵐ[P]
          {μ | μ (closedBallUnion y) = 0}.indicator 1 := by
        filter_upwards [ae_mem_locallyFiniteSet hp] with μ hLF
        have hLF' := add_finset_dirac_mem_locallyFiniteSet (y := y) hLF
        have hsum_dir : (∑ i : Fin n, Measure.dirac (y i)) (closedBallUnion y) = n := by
          rw [_root_.sum_apply]
          have hmem (i : Fin n) : y i ∈ closedBallUnion y :=
            mem_iUnion.mpr ⟨i, Metric.mem_closedBall_self (norm_nonneg (y i))⟩
          simp [Measure.dirac_apply' _ (measurableSet_closedBallUnion y), hmem]
        have hadd_meas : (μ + ∑ i : Fin n, Measure.dirac (y i)) (closedBallUnion y) =
            μ (closedBallUnion y) + n := by rw [add_apply, hsum_dir]
        by_cases h0 : μ (closedBallUnion y) = 0
        · simp only [mem_ofPred_eq, h0, indicator_of_mem, Pi.one_apply]
          exact (snipeTupleKernel_eq_one_iff hLF').mpr ⟨hy, by simp [hadd_meas, h0]⟩
        · simp only [mem_ofPred_eq, h0, indicator_of_notMem, not_false_eq_true]
          have h01 : snipeTupleKernel n y (μ + ∑ i : Fin n, Measure.dirac (y i)) = 0 ∨
              snipeTupleKernel n y (μ + ∑ i : Fin n, Measure.dirac (y i)) = 1 := by
            dsimp [snipeTupleKernel]
            by_cases hm : (y, μ + ∑ i : Fin n, Measure.dirac (y i)) ∈
                {p : (Fin n → EuclideanSpace ℝ (Fin 2)) × Measure _ |
                  IsPairwiseSnipingTuple p.1 ∧ p.2 ∈ locallyFiniteSet ∧
                    locallyFiniteSet.indicator (fun ν ↦ ν (closedBallUnion p.1)) p.2 = (n : ℝ≥0∞)}
            · right; rw [indicator_of_mem hm]; rfl
            · left; rw [indicator_of_notMem hm]
          refine h01.resolve_right fun h1 ↦ h0 ?_
          have hvol := ((snipeTupleKernel_eq_one_iff hLF').mp h1).2
          dsimp only [id] at hvol; rw [hadd_meas] at hvol
          exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top n)).mp
            (by simpa [zero_add] using hvol)
      have hvp := hp.voidProb_eq (measurableSet_closedBallUnion y)
      rw [Measure.voidProb_def] at hvp
      rw [lintegral_congr_ae hae_eq, lintegral_indicator_one
        (measurableSet_eq_fun (Measure.measurable_coe (measurableSet_closedBallUnion y))
          measurable_const)]
      have hfin_vol : (volume : Measure (EuclideanSpace ℝ (Fin 2))) (closedBallUnion y) ≠ ∞ := by
        have hbi : closedBallUnion y = ⋃ i ∈ Finset.univ, Metric.closedBall (y i) ‖y i‖ := by
          simp [closedBallUnion]
        exact ((hbi ▸ measure_biUnion_finset_le _ _).trans_lt
          (ENNReal.sum_lt_top.mpr fun i _ ↦ measure_closedBall_lt_top)).ne
      have hvol_eq : (volume : Measure (EuclideanSpace ℝ (Fin 2))) (closedBallUnion y) =
          (ENNReal.ofReal (sniperDiskVol y)) := by
        rw [sniperDiskVol_def, ← closedBallUnion, measureReal_def, ENNReal.ofReal_toReal hfin_vol]
      change P {ω | id ω (closedBallUnion y) = 0} = _
      rw [hvp, hvol_eq, ENNReal.ofReal_eq_coe_nnreal (sniperDiskVol_nonneg y), ENNReal.expNeg_coe]
      simp [ENNReal.ofReal]
    · simp only [mem_ofPred_eq, hy, indicator_of_notMem, not_false_eq_true]
      have hzero (μ : Measure (EuclideanSpace ℝ (Fin 2))) : snipeTupleKernel n y μ = 0 := by
        dsimp [snipeTupleKernel]
        rw [indicator_of_notMem (fun (hm : IsPairwiseSnipingTuple y ∧ _) ↦ hy hm.1)]
      simp [hzero]
  have hpair_eq : ((Nat.factorial n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (cCoeff n) =
      ∫⁻ r in {r : Fin n → EuclideanSpace ℝ (Fin 2) | IsPairwiseSnipingTuple r},
        ENNReal.ofReal (Real.exp (-sniperDiskVol r)) ∂volume := by
    have hmecke : (∫⁻ μ, factorialLIntegral n μ (fun y ↦ snipeTupleKernel n y μ) ∂P) =
        ∫⁻ y, ∫⁻ μ, snipeTupleKernel n y (μ + ∑ i : Fin n, Measure.dirac (y i)) ∂P
          ∂Measure.pi (fun _ : Fin n ↦ volume) :=
      lintegral_factorialLIntegral_param hp n (measurable_snipeTupleKernel n)
    rw [hfact_mul, hmecke]; simp_rw [hinner]
    rw [← MeasureTheory.volume_pi, lintegral_indicator (measurableSet_isPairwiseSnipingTuple n)]
  let f : (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞ :=
    fun r ↦ ENNReal.ofReal (Real.exp (-sniperDiskVol r))
  have hf_meas : Measurable f := (measurable_sniperDiskVol n).neg.exp.ennreal_ofReal
  have hperm_int (σ : Equiv.Perm (Fin n)) :
      ∫⁻ r in YSet n, f r ∂volume = ∫⁻ r, (YSet n).indicator f (r ∘ σ) ∂volume := by
    have hmp := volume_measurePreserving_piCongrLeft
      (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2)) σ.symm
    rw [← lintegral_indicator (measurableSet_YSet n),
      ← hmp.lintegral_comp (hf_meas.indicator (measurableSet_YSet n))]
    refine lintegral_congr fun r ↦ ?_; congr 1; ext i
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
  have hsum_perm : ((Nat.factorial n : ℕ) : ℝ≥0∞) * ∫⁻ r in YSet n, f r ∂volume =
      (n : ℝ≥0∞) * ∫⁻ r in {r | IsPairwiseSnipingTuple r}, f r ∂volume := by
    calc ((Nat.factorial n : ℕ) : ℝ≥0∞) * ∫⁻ r in YSet n, f r ∂volume
        = ∑ σ : Equiv.Perm (Fin n), ∫⁻ r, (YSet n).indicator f (r ∘ σ) ∂volume := by
          simp_rw [← hperm_int, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
            Fintype.card_fin, nsmul_eq_mul]
      _ = ∫⁻ r, ∑ σ : Equiv.Perm (Fin n), (YSet n).indicator f (r ∘ σ) ∂volume :=
          (lintegral_finsetSum _ fun σ _ ↦ (hf_meas.indicator (measurableSet_YSet n)).comp
            (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i))).symm
      _ = ∫⁻ r, {r | IsPairwiseSnipingTuple r}.indicator (fun r ↦ (n : ℝ≥0∞) * f r) r ∂volume := by
          refine lintegral_congr fun r ↦ ?_; by_cases hr : IsPairwiseSnipingTuple r
          · simp only [mem_ofPred_eq, hr, indicator_of_mem]
            have hterm (σ : Equiv.Perm (Fin n)) : (YSet n).indicator f (r ∘ σ) =
                {σ : Equiv.Perm (Fin n) | IsCounterclockwiseOrder (r ∘ σ)}.indicator
                  (fun _ ↦ f r) σ := by
              by_cases hσ : IsCounterclockwiseOrder (r ∘ σ)
              · have hmem : r ∘ σ ∈ YSet n :=
                  ⟨(isPairwiseSnipingTuple_comp_perm_iff σ r).mpr hr, hσ⟩
                rw [indicator_of_mem hmem, indicator_of_mem hσ]
                dsimp [f]; rw [sniperDiskVol_comp_perm]
              · have hnot : r ∘ σ ∉ YSet n := fun h ↦ hσ h.2
                rw [indicator_of_notMem hnot, indicator_of_notMem hσ]
            rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ]
            simp only [Set.indicator_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, nsmul_eq_mul]
            have hcard := card_perm_isCounterclockwiseOrder hn hr
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
            change (Finset.card (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
                IsCounterclockwiseOrder (r ∘ σ)) : ℝ≥0∞) * f r = (n : ℝ≥0∞) * f r
            rw [hcard]
          · simp only [mem_ofPred_eq, hr, indicator_of_notMem, not_false_eq_true]
            exact Finset.sum_eq_zero fun σ _ ↦ indicator_of_notMem
              (fun (h : r ∘ σ ∈ YSet n) ↦ hr ((isPairwiseSnipingTuple_comp_perm_iff σ r).mp h.1)) _
      _ = (n : ℝ≥0∞) * ∫⁻ r in {r | IsPairwiseSnipingTuple r}, f r ∂volume := by
          rw [lintegral_indicator (measurableSet_isPairwiseSnipingTuple n),
            ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n)]
  have hc_pos : (Nat.factorial n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hc_top : (Nat.factorial n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hY_eq : (n : ℝ≥0∞) * ENNReal.ofReal (cCoeff n) = ∫⁻ r in YSet n, f r ∂volume :=
    (ENNReal.mul_right_inj hc_pos hc_top).mp (by rw [mul_left_comm, hpair_eq, hsum_perm])
  have hlt_top : ∫⁻ r in YSet n, f r ∂volume < ∞ :=
    hY_eq ▸ ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) ENNReal.ofReal_lt_top
  have hint : IntegrableOn (fun r ↦ Real.exp (-sniperDiskVol r)) (YSet n) volume :=
    ⟨(measurable_sniperDiskVol n).neg.exp.aestronglyMeasurable.restrict, by
      simpa [HasFiniteIntegral, f, Real.eNorm_of_nonneg (Real.exp_pos _).le] using hlt_top⟩
  have hreal_eq : ENNReal.ofReal ((n : ℝ) * cCoeff n) =
      ENNReal.ofReal (∫ r in YSet n, Real.exp (-sniperDiskVol r)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), show ENNReal.ofReal (n : ℝ) = (n : ℝ≥0∞) by simp,
      hY_eq, ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  have hr_eq : (n : ℝ) * cCoeff n = ∫ r in YSet n, Real.exp (-sniperDiskVol r) :=
    (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (Nat.cast_nonneg n)
      (integral_nonneg fun _ ↦ Nat.cast_nonneg _))
      (setIntegral_nonneg (measurableSet_YSet n) fun _ _ ↦ (Real.exp_pos _).le)).mp hreal_eq
  rw [← hr_eq, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn))]

/-- Expected number of points sniping the origin is `c_1 = 1`. -/
theorem cCoeff_one_eq_one : cCoeff 1 = 1 := by
  rw [cCoeff_eq_counterclockwise_integral (by decide : 1 ≤ 1)]
  simp only [Nat.cast_one, inv_one, one_mul]
  let e := MeasurableEquiv.funUnique (Fin 1) (EuclideanSpace ℝ (Fin 2))
  have hmp := volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin 2))
  have hY1 : YSet 1 =ᵐ[volume] univ := by
    have hcomp : (YSet 1)ᶜ = e ⁻¹' {(0 : EuclideanSpace ℝ (Fin 2))} := by
      ext r; simp only [mem_compl_iff, mem_YSet_iff, isPairwiseSnipingTuple_iff,
        isCounterclockwiseOrder_one, and_true, mem_preimage, mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun h0 h ↦ h.1 0 (by simpa [e] using h0)⟩
      by_contra hne; refine h ⟨fun i ↦ ?_, fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))⟩
      rw [Subsingleton.elim i 0]; simpa [e] using hne
    have hpre_meas := hmp.measure_preimage
      (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 2))).nullMeasurableSet
    rw [ae_eq_univ, hcomp]; exact hpre_meas.trans (measure_singleton 0)
  have h1 : (∫ r in YSet 1, Real.exp (-sniperDiskVol r)) =
      ∫ r : Fin 1 → EuclideanSpace ℝ (Fin 2), Real.exp (-sniperDiskVol r) := by
    rw [setIntegral_congr_set hY1, setIntegral_univ]
  have h2 : (∫ r : Fin 1 → EuclideanSpace ℝ (Fin 2), Real.exp (-sniperDiskVol r)) =
      ∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-Real.pi * ‖x‖ ^ 2) := by
    have hpt (r : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
        Real.exp (-sniperDiskVol r) = Real.exp (-Real.pi * ‖e r‖ ^ 2) := by
      have hr_eq : r = fun _ : Fin 1 ↦ e r := by
        ext i j; exact congrArg (fun k ↦ (r k).ofLp j) (Subsingleton.elim i 0)
      have hvol : sniperDiskVol r = Real.pi * ‖e r‖ ^ 2 := by
        conv_lhs => rw [hr_eq]; exact sniperDiskVol_fin_one (e r)
      rw [hvol, neg_mul]
    simp_rw [hpt]; exact hmp.integral_comp' (g := fun x ↦ Real.exp (-Real.pi * ‖x‖ ^ 2))
  have h3 : (∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-Real.pi * ‖x‖ ^ 2)) =
      ∫ y : Fin 2 → ℝ, ∏ i : Fin 2, Real.exp (-Real.pi * y i ^ 2) := by
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hnorm : ‖WithLp.toLp 2 y‖ ^ 2 = ∑ i : Fin 2, y i ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
      simp [Real.norm_eq_abs, sq_abs]
    change Real.exp (-Real.pi * ‖WithLp.toLp 2 y‖ ^ 2) = _
    rw [hnorm]; simp only [neg_mul, Finset.mul_sum, Real.exp_sum]
  rw [h1, h2, h3, integral_fintype_prod_volume_eq_pow (fun t : ℝ ↦ Real.exp (-Real.pi * t ^ 2)),
    Fintype.card_fin, integral_gaussian Real.pi, div_self Real.pi_ne_zero, Real.sqrt_one, one_pow]

/-- **Alternating-sum formula** `P = c_2 - c_3 + c_4 - c_5`. -/
theorem unscathedProb_eq_alternating_sum :
    unscathedProb = cCoeff 2 - cCoeff 3 + cCoeff 4 - cCoeff 5 := by
  have hIcc : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  rw [unscathedProb_eq_one_add_alternating_sum, hIcc,
    Finset.sum_insert (by decide : 1 ∉ ({2, 3, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : 2 ∉ ({3, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : 3 ∉ ({4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : 4 ∉ ({5} : Finset ℕ)), Finset.sum_singleton]
  norm_num [cCoeff_one_eq_one]; ring

end PoissonSniping

end Papers.arxiv_2409_06068

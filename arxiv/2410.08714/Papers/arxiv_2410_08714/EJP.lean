module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Walzer, Marvin Williams, "A Simple
   yet Exact Analysis of the MultiQueue", arXiv:2410.08714, https://arxiv.org/abs/2410.08714.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2410_08714.Defs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2410_08714.CanKicking
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Exponential-Jump Process and Billiard-Ball Semantics (Section 5.2)

This module formalizes the Exponential-Jump Process (EJP), its candidate stationary product of
exponentials `π = ⨂ᵢ Exp(λᵢ)`, translation invariance on gap vectors, the equivalent billiard-ball
semantics (`main.tex`, lines 645–687), and the volume-preserving coordinate transformations used to
prove `lem:intensity` and `thm:ejp-stationary` in `EJPBranch` and `EJPStationary`.

## Main definitions

* `EJPState n`: gap vector `(d₀, …, dₙ₋₂) : Fin (n - 1) → ℝ` with `dᵢ = tᵢ₊₁ - tᵢ`.
* `ejpRate`, `ejpStationaryMeasure`, `ejpDensity`: exponential rates `λᵢ = n · σ_{≤ i+1} - (i + 1)`,
  product stationary distribution `π = ⨂ᵢ Exp(λᵢ)`, and Lebesgue density `f_π`.
* `ejpStepPositions`, `ejpGapStep`, `ejpStepMeasure`: sorted-jump `(EJP)` dynamics and one-step
  pushforward measure on gap vectors.
* `cumGap`, `billiardActive`, `billiardState`, `ejpIntensityMeasure`: billiard-ball semantics and
  transitional-state intensity measure `η(·, i)`.

## Main results

* `ejpGapsOfPositions_ejpStepPositions`: translation invariance of `(EJP)` on gaps.
* `billiardState_eq_ejpGapStep`: exact equivalence between sorted-jump and billiard-ball semantics.
* `ejpStationaryMeasure_eq_withDensity`: Lebesgue density representation of `ejpStationaryMeasure`.
* `measurePreserving_invMapLt`: volume-preserving coordinate-shift bijection for the intensity
  calculation in `EJPBranch`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2410_08714

/-! ### Core definitions for the Exponential-Jump Process (EJP) -/

/-- State space of gap vectors `(d₀, …, dₙ₋₂)` for `n` tokens on `ℝ` (`dᵢ = tᵢ₊₁ - tᵢ`). -/
abbrev EJPState (n : ℕ) := Fin (n - 1) → ℝ

/-- Exponential rate `λᵢ = n · σ_{≤ i+1} - (i + 1)` of the `i`-th gap (`main.tex`, line 270). -/
def ejpRate {n : ℕ} (σ : PMF (Fin n)) (i : Fin (n - 1)) : ℝ :=
  (n : ℝ) * cdf σ ⟨i.1, by omega⟩ - ((i.1 + 1 : ℕ) : ℝ)

/-- Candidate stationary product measure `π = ⨂ᵢ Exp(λᵢ)` (`main.tex`, line 270). -/
def ejpStationaryMeasure {n : ℕ} (σ : PMF (Fin n)) : Measure (EJPState n) :=
  Measure.pi fun i : Fin (n - 1) => expMeasure (ejpRate σ i)

/-- Lebesgue density `f_π(d) = ∏ᵢ exponentialPDF (λᵢ) (dᵢ)` of `ejpStationaryMeasure σ`. -/
def ejpDensity {n : ℕ} (σ : PMF (Fin n)) (d : EJPState n) : ℝ≥0∞ :=
  ∏ i : Fin (n - 1), exponentialPDF (ejpRate σ i) (d i)

/-- Token positions reconstructed from a gap vector with `t₀ = 0`: `t_k = ∑_{j < k} d_j`. -/
def ejpPositionsOfGaps {n : ℕ} (d : EJPState n) (k : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => j.1 < k.1), d j

/-- Gap vector extracted from token positions: `d_j = t_{j+1} - t_j`. -/
def ejpGapsOfPositions {n : ℕ} (t : Fin n → ℝ) (j : Fin (n - 1)) : ℝ :=
  t ⟨j.1 + 1, by omega⟩ - t ⟨j.1, by omega⟩

/-- One step of `(EJP)` on token positions: advance token `i` by `x` and re-sort
(`main.tex`, line 261). -/
def ejpStepPositions {n : ℕ} (t : Fin n → ℝ) (i : Fin n) (x : ℝ) : Fin n → ℝ :=
  (Function.update t i (t i + x)) ∘ Tuple.sort (Function.update t i (t i + x))

/-- Induced one-step map of `(EJP)` on gap vectors (`main.tex`, line 646). -/
def ejpGapStep {n : ℕ} (d : EJPState n) (i : Fin n) (x : ℝ) : EJPState n :=
  ejpGapsOfPositions (ejpStepPositions (ejpPositionsOfGaps d) i x)

/-- One-step pushforward distribution on `EJPState n` from initial law `μ` under `(EJP)` with
choice distribution `σ` and jump size `Exp(1)`. -/
def ejpStepMeasure {n : ℕ} (σ : PMF (Fin n)) (μ : Measure (EJPState n)) : Measure (EJPState n) :=
  (μ.prod (σ.toMeasure.prod (expMeasure 1))).map (fun z => ejpGapStep z.1 z.2.1 z.2.2)

/-- Cumulative gap `∑_{i₀ ≤ j < k} d_j` travelled before momentum transfers from ball `i₀` to
ball `k` in the billiard-ball semantics (`main.tex`, lines 660–661). -/
def cumGap {n : ℕ} (d : EJPState n) (i₀ k : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => i₀.1 ≤ j.1 ∧ j.1 < k.1), d j

/-- Index of the currently moving billiard ball after total traversed distance `s ≥ 0` starting
from ball `i₀` (`main.tex`, lines 660–663). -/
def billiardActive {n : ℕ} (d : EJPState n) (i₀ : Fin n) (s : ℝ) : Fin n :=
  if h : (Finset.univ.filter fun k : Fin n => i₀.1 ≤ k.1 ∧ cumGap d i₀ k ≤ s).Nonempty then
    (Finset.univ.filter fun k : Fin n => i₀.1 ≤ k.1 ∧ cumGap d i₀ k ≤ s).max' h
  else i₀

/-- Gap vector in the billiard-ball semantics after total traversed distance `s` from `(d, i₀)`. -/
def billiardState {n : ℕ} (d : EJPState n) (i₀ : Fin n) (s : ℝ) : EJPState n :=
  let k := billiardActive d i₀ s
  let δ := s - cumGap d i₀ k
  fun j =>
    if j.1 + 1 < i₀.1 then d j
    else if j.1 + 1 = i₀.1 then
      if hlt : i₀.1 < k.1 then d j + d ⟨i₀.1, by omega⟩ else d j + δ
    else if hjk : j.1 + 1 < k.1 then d ⟨j.1 + 1, by omega⟩
    else if j.1 + 1 = k.1 then δ
    else if j.1 = k.1 then d j - δ
    else d j

/-- Transitional-state intensity measure `η(·, i)` for ball `i` (`main.tex`, lines 676–687):
for measurable `A ⊆ EJPState n`, `ejpIntensityMeasure σ i A` is the expected Lebesgue length of
`{s ∈ [0, X) | billiardActive d₀ i* s = i ∧ billiardState d₀ i* s ∈ A}` under
`(d₀, i*, X) ~ π × σ × Exp(1)`. -/
def ejpIntensityMeasure {n : ℕ} (σ : PMF (Fin n)) (i : Fin n) : Measure (EJPState n) :=
  Measure.ofMeasurable
    (fun A _ =>
      ∫⁻ z, (∫⁻ s in Ico 0 z.2.2,
          Set.indicator
            {s : ℝ | billiardActive z.1 z.2.1 s = i ∧ ejpGapStep z.1 z.2.1 s ∈ A}
            (fun _ => (1 : ℝ≥0∞)) s ∂volume)
        ∂((ejpStationaryMeasure σ).prod (σ.toMeasure.prod (expMeasure 1))))
    (by simp)
    (by
      intro f hf hdisj
      have hpoint : ∀ (z : EJPState n × Fin n × ℝ) (s : ℝ),
          Set.indicator
            {s : ℝ | billiardActive z.1 z.2.1 s = i ∧ ejpGapStep z.1 z.2.1 s ∈ ⋃ m, f m}
            (fun _ => (1 : ℝ≥0∞)) s =
          ∑' m : ℕ, Set.indicator
            {s : ℝ | billiardActive z.1 z.2.1 s = i ∧ ejpGapStep z.1 z.2.1 s ∈ f m}
            (fun _ => (1 : ℝ≥0∞)) s := by
        intro z s
        by_cases hact : billiardActive z.1 z.2.1 s = i
        · by_cases hmem : ejpGapStep z.1 z.2.1 s ∈ ⋃ m, f m
          · obtain ⟨m₀, hm₀⟩ := mem_iUnion.mp hmem
            have hmemS : s ∈ {s : ℝ |
                billiardActive z.1 z.2.1 s = i ∧ ejpGapStep z.1 z.2.1 s ∈ ⋃ m, f m} := ⟨hact, hmem⟩
            have hmem0 : s ∈ {s : ℝ |
                billiardActive z.1 z.2.1 s = i ∧ ejpGapStep z.1 z.2.1 s ∈ f m₀} := ⟨hact, hm₀⟩
            rw [Set.indicator_of_mem hmemS]
            symm
            rw [tsum_eq_single m₀]
            · exact Set.indicator_of_mem hmem0 _
            · intro m hm
              have hnot : s ∉ {s : ℝ |
                  billiardActive z.1 z.2.1 s = i ∧ ejpGapStep z.1 z.2.1 s ∈ f m} :=
                fun h => Set.disjoint_left.mp (hdisj hm.symm) hm₀ h.2
              exact Set.indicator_of_notMem hnot _
          · have hnotS : s ∉ {s : ℝ |
                billiardActive z.1 z.2.1 s = i ∧ ejpGapStep z.1 z.2.1 s ∈ ⋃ m, f m} :=
              fun h => hmem h.2
            rw [Set.indicator_of_notMem hnotS]
            refine (tsum_eq_zero_iff.mpr fun m => ?_).symm
            have hnot : s ∉ {s : ℝ |
                billiardActive z.1 z.2.1 s = i ∧ ejpGapStep z.1 z.2.1 s ∈ f m} :=
              fun h => hmem (mem_iUnion.mpr ⟨m, h.2⟩)
            exact Set.indicator_of_notMem hnot _
        · have hnotS : s ∉ {s : ℝ |
              billiardActive z.1 z.2.1 s = i ∧ ejpGapStep z.1 z.2.1 s ∈ ⋃ m, f m} :=
            fun h => hact h.1
          rw [Set.indicator_of_notMem hnotS]
          refine (tsum_eq_zero_iff.mpr fun m => ?_).symm
          have hnot : s ∉ {s : ℝ |
              billiardActive z.1 z.2.1 s = i ∧ ejpGapStep z.1 z.2.1 s ∈ f m} :=
            fun h => hact h.1
          exact Set.indicator_of_notMem hnot _
      have hmeas_billiard : ∀ m : ℕ, Measurable
          (fun p : (EJPState n × Fin n × ℝ) × ℝ =>
            Set.indicator
              {p : (EJPState n × Fin n × ℝ) × ℝ |
                billiardActive p.1.1 p.1.2.1 p.2 = i ∧ ejpGapStep p.1.1 p.1.2.1 p.2 ∈ f m}
              (fun _ => (1 : ℝ≥0∞)) p) := by
        intro m
        have hcum : ∀ i₀ k : Fin n, Measurable (fun d : EJPState n => cumGap d i₀ k) := fun i₀ k =>
          Finset.measurable_sum _ fun j _ => measurable_pi_apply j
        have hact_meas : MeasurableSet
            {p : (EJPState n × Fin n × ℝ) × ℝ | billiardActive p.1.1 p.1.2.1 p.2 = i} := by
          have hset : {p : (EJPState n × Fin n × ℝ) × ℝ | billiardActive p.1.1 p.1.2.1 p.2 = i} =
              ⋃ (i₀ : Fin n),
                ({p : (EJPState n × Fin n × ℝ) × ℝ | p.1.2.1 = i₀} ∩
                  {p : (EJPState n × Fin n × ℝ) × ℝ | billiardActive p.1.1 i₀ p.2 = i}) := by
            ext p; simp
          rw [hset]
          refine MeasurableSet.iUnion fun i₀ =>
            (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp measurable_fst))
              measurable_const).inter ?_
          have hdec : {p : (EJPState n × Fin n × ℝ) × ℝ | billiardActive p.1.1 i₀ p.2 = i} =
              ⋃ (S : Finset (Fin n)),
                (⋂ k ∈ S, {p : (EJPState n × Fin n × ℝ) × ℝ | i₀.1 ≤ k.1 ∧
                  cumGap p.1.1 i₀ k ≤ p.2}) ∩
                (⋂ k ∈ (Finset.univ.filter (· ∉ S)), {p : (EJPState n × Fin n × ℝ) × ℝ |
                  ¬ (i₀.1 ≤ k.1 ∧ cumGap p.1.1 i₀ k ≤ p.2)}) ∩
                {p : (EJPState n × Fin n × ℝ) × ℝ |
                  (if h : S.Nonempty then S.max' h else i₀) = i} := by
            ext p
            simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, Finset.mem_filter,
              Finset.mem_univ, true_and]
            constructor
            · intro h
              refine ⟨Finset.univ.filter fun k : Fin n => i₀.1 ≤ k.1 ∧ cumGap p.1.1 i₀ k ≤ p.2,
                ⟨fun k hk => (Finset.mem_filter.mp hk).2,
                 fun k hk => fun h' => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h'⟩)⟩, h⟩
            · rintro ⟨S, ⟨h1, h2⟩, h3⟩
              have hSeq : (Finset.univ.filter fun k : Fin n => i₀.1 ≤ k.1 ∧
                cumGap p.1.1 i₀ k ≤ p.2) = S := by
                ext k
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun hk => by by_contra hnot; exact h2 k hnot hk, fun hk => h1 k hk⟩
              unfold billiardActive
              rwa [hSeq]
          rw [hdec]
          refine MeasurableSet.iUnion fun S =>
            ((Finset.measurableSet_biInter S fun k _ =>
              (MeasurableSet.const _).inter
                (measurableSet_le ((hcum i₀ k).comp (measurable_fst.comp measurable_fst))
                  measurable_snd)).inter
            (Finset.measurableSet_biInter (Finset.univ.filter (· ∉ S)) fun k _ =>
              ((MeasurableSet.const _).inter
                (measurableSet_le ((hcum i₀ k).comp (measurable_fst.comp measurable_fst))
                  measurable_snd)).compl)).inter
            (MeasurableSet.const _)
        have hstep_meas : Measurable
            (fun p : (EJPState n × Fin n × ℝ) × ℝ => ejpGapStep p.1.1 p.1.2.1 p.2) := by
          have hpos_m : Measurable (fun d : EJPState n => ejpPositionsOfGaps d) :=
            measurable_pi_iff.mpr fun k => Finset.measurable_sum _ fun j _ => measurable_pi_apply j
          have hgaps_m : Measurable (fun t : Fin n → ℝ => ejpGapsOfPositions t) :=
            measurable_pi_iff.mpr fun j =>
              (measurable_pi_apply _).sub (measurable_pi_apply _)
          have hupd_m : Measurable (fun p : (EJPState n × Fin n × ℝ) × ℝ =>
              Function.update (ejpPositionsOfGaps p.1.1) p.1.2.1
                (ejpPositionsOfGaps p.1.1 p.1.2.1 + p.2)) := by
            refine measurable_pi_iff.mpr fun k => ?_
            have hfun : (fun p : (EJPState n × Fin n × ℝ) × ℝ =>
                Function.update (ejpPositionsOfGaps p.1.1) p.1.2.1
                  (ejpPositionsOfGaps p.1.1 p.1.2.1 + p.2) k) =
                fun p => if k = p.1.2.1 then ejpPositionsOfGaps p.1.1 k + p.2
                  else ejpPositionsOfGaps p.1.1 k := by
              funext p
              by_cases hk : k = p.1.2.1
              · subst hk; simp
              · simp [hk]
            rw [hfun]
            refine Measurable.ite
              (measurableSet_eq_fun measurable_const
                (measurable_fst.comp (measurable_snd.comp measurable_fst)))
              (((measurable_pi_apply k).comp
                (hpos_m.comp (measurable_fst.comp measurable_fst))).add measurable_snd)
              ((measurable_pi_apply k).comp (hpos_m.comp (measurable_fst.comp measurable_fst)))
          exact hgaps_m.comp ((measurable_comp_sort n).comp hupd_m)
        exact measurable_const.indicator (hact_meas.inter (hstep_meas (hf m)))
      simp_rw [hpoint]
      have hinner : ∀ z : EJPState n × Fin n × ℝ,
          (∫⁻ s in Ico 0 z.2.2,
            ∑' m : ℕ, Set.indicator
              {s : ℝ | billiardActive z.1 z.2.1 s = i ∧ ejpGapStep z.1 z.2.1 s ∈ f m}
              (fun _ => (1 : ℝ≥0∞)) s ∂volume) =
          ∑' m : ℕ, ∫⁻ s in Ico 0 z.2.2,
            Set.indicator
              {s : ℝ | billiardActive z.1 z.2.1 s = i ∧ ejpGapStep z.1 z.2.1 s ∈ f m}
              (fun _ => (1 : ℝ≥0∞)) s ∂volume := fun z =>
        lintegral_tsum fun m =>
          ((hmeas_billiard m).comp (measurable_const.prodMk measurable_id)).aemeasurable
      simp_rw [hinner]
      refine lintegral_tsum fun m => ?_
      have hmeas_int : Measurable (fun z : EJPState n × Fin n × ℝ =>
          ∫⁻ s in Ico 0 z.2.2,
            Set.indicator
              {s : ℝ | billiardActive z.1 z.2.1 s = i ∧ ejpGapStep z.1 z.2.1 s ∈ f m}
              (fun _ => (1 : ℝ≥0∞)) s ∂volume) := by
        have hrew : (fun z : EJPState n × Fin n × ℝ =>
            ∫⁻ s in Ico 0 z.2.2,
              Set.indicator
                {s : ℝ | billiardActive z.1 z.2.1 s = i ∧ ejpGapStep z.1 z.2.1 s ∈ f m}
                (fun _ => (1 : ℝ≥0∞)) s ∂volume) =
            fun z => ∫⁻ s, (Ico (0 : ℝ) z.2.2).indicator
              (fun s => Set.indicator
                {s : ℝ | billiardActive z.1 z.2.1 s = i ∧ ejpGapStep z.1 z.2.1 s ∈ f m}
                (fun _ => (1 : ℝ≥0∞)) s) s ∂volume := by
          funext z; exact (lintegral_indicator measurableSet_Ico _).symm
        rw [hrew]
        refine Measurable.lintegral_prod_right ?_
        have hind : (Function.uncurry fun (z : EJPState n × Fin n × ℝ) (s : ℝ) =>
            (Ico (0 : ℝ) z.2.2).indicator
              (fun s => Set.indicator
                {s : ℝ | billiardActive z.1 z.2.1 s = i ∧ ejpGapStep z.1 z.2.1 s ∈ f m}
                (fun _ => (1 : ℝ≥0∞)) s) s) =
            fun p => if (0 ≤ p.2 ∧ p.2 < p.1.2.2) then
              Set.indicator
                {p : (EJPState n × Fin n × ℝ) × ℝ |
                  billiardActive p.1.1 p.1.2.1 p.2 = i ∧ ejpGapStep p.1.1 p.1.2.1 p.2 ∈ f m}
                (fun _ => (1 : ℝ≥0∞)) p
              else 0 := by
          funext ⟨z, s⟩
          dsimp only [Function.uncurry]
          by_cases h : 0 ≤ s ∧ s < z.2.2
          · rw [Set.indicator_of_mem (show s ∈ Ico (0 : ℝ) z.2.2 from h)]
            simp only [h]
            rfl
          · rw [Set.indicator_of_notMem (show s ∉ Ico (0 : ℝ) z.2.2 from h)]
            simp only [h, ↓reduceIte]
        rw [hind]
        exact Measurable.ite
          ((measurableSet_le measurable_const measurable_snd).inter
            (measurableSet_lt measurable_snd
              (measurable_snd.comp (measurable_snd.comp measurable_fst))))
          (hmeas_billiard m) measurable_const
      exact hmeas_int.aemeasurable)

/-! ### Basic rate, density, and measurability properties -/

/-- Under `(☆)`, every EJP rate `λᵢ = n · σ_{≤ i+1} - (i + 1)` is strictly positive. -/
theorem ejpRate_pos {n : ℕ} {σ : PMF (Fin n)} (hσ : SatisfiesStar σ) (i : Fin (n - 1)) :
    0 < ejpRate σ i := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (by have := i.2; omega)
  have hstar := (satisfiesStar_iff σ).mp hσ i
  rw [div_lt_iff₀ hn] at hstar
  unfold ejpRate
  linarith

/-- `ejpStationaryMeasure σ` is a probability measure whenever `SatisfiesStar σ`. -/
theorem isProbabilityMeasure_ejpStationaryMeasure {n : ℕ} {σ : PMF (Fin n)}
    (hσ : SatisfiesStar σ) : IsProbabilityMeasure (ejpStationaryMeasure σ) := by
  unfold ejpStationaryMeasure
  have : ∀ i : Fin (n - 1), IsProbabilityMeasure (expMeasure (ejpRate σ i)) := fun i =>
    isProbabilityMeasure_expMeasure (ejpRate_pos hσ i)
  infer_instance

/-- Density representation of `ejpStationaryMeasure σ`. -/
theorem ejpStationaryMeasure_eq_withDensity {n : ℕ} {σ : PMF (Fin n)} (hσ : SatisfiesStar σ) :
    ejpStationaryMeasure σ = (volume : Measure (EJPState n)).withDensity (ejpDensity σ) := by
  have : ∀ i : Fin (n - 1), IsProbabilityMeasure (expMeasure (ejpRate σ i)) := fun i =>
    isProbabilityMeasure_expMeasure (ejpRate_pos hσ i)
  have h1 : ∀ i : Fin (n - 1), expMeasure (ejpRate σ i) =
      volume.withDensity (exponentialPDF (ejpRate σ i)) := fun i =>
    TauCeti.Probability.expMeasure_eq_withDensity _
  have : ∀ i : Fin (n - 1), SigmaFinite (volume.withDensity (exponentialPDF (ejpRate σ i))) :=
    fun i => by rw [← TauCeti.Probability.expMeasure_eq_withDensity _]; infer_instance
  unfold ejpStationaryMeasure ejpDensity
  simp_rw [h1]
  exact TauCeti.pi_withDensity (fun _ : Fin (n - 1) => (volume : Measure ℝ))
    (fun i => (measurable_exponentialPDFReal _).ennreal_ofReal)

/-- Virtual right-adjacent rate `λ_k` (with virtual `λ_{n-1} = 0`). -/
def ejpRateCur {n : ℕ} (σ : PMF (Fin n)) (k : Fin n) : ℝ :=
  if h : k.1 < n - 1 then ejpRate σ ⟨k.1, h⟩ else 0

/-- Virtual left-adjacent rate `λ_{k-1}` (with virtual `λ_{-1} = 0`). -/
def ejpRatePrev {n : ℕ} (σ : PMF (Fin n)) (k : Fin n) : ℝ :=
  if h : 0 < k.1 then ejpRate σ ⟨k.1 - 1, by omega⟩ else 0

/-- Unified rate-difference identity: for every `k : Fin n`,
`ejpRateCur σ k - ejpRatePrev σ k + 1 = n · σ(k)` (`main.tex`, lines 719, 725, 747). -/
theorem ejpRate_diff_add_one {n : ℕ} (σ : PMF (Fin n)) (k : Fin n) :
    ejpRateCur σ k - ejpRatePrev σ k + 1 = (n : ℝ) * (σ k).toReal := by
  have hsum_one : ∑ j : Fin n, (σ j).toReal = 1 := by
    have htsum : ∑ j : Fin n, σ j = 1 := by simpa [tsum_fintype] using σ.tsum_coe
    have hne : ∀ j : Fin n, σ j ≠ ∞ := fun j => PMF.apply_ne_top σ j
    rw [← ENNReal.toReal_sum (fun j _ => hne j), htsum, ENNReal.toReal_one]
  unfold ejpRateCur ejpRatePrev
  split_ifs with h1 h2 h2
  · -- `0 < k.1 < n - 1`
    unfold ejpRate
    rw [cdf_eq_sum, cdf_eq_sum]
    have hfilt : (Finset.univ.filter fun j : Fin n => j.1 ≤ k.1) =
        insert k (Finset.univ.filter fun j : Fin n => j.1 ≤ k.1 - 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : k ∉ Finset.univ.filter (fun j : Fin n => j.1 ≤ k.1 - 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt, Finset.sum_insert hnot]
    have hsub : ((k.1 - 1 + 1 : ℕ) : ℝ) = (k.1 : ℝ) := by exact_mod_cast Nat.sub_add_cancel h2
    rw [hsub]
    push_cast; ring
  · -- `k.1 = 0 < n - 1`
    have hk0 : k.1 = 0 := by omega
    unfold ejpRate
    rw [cdf_eq_sum]
    have hfilt : (Finset.univ.filter fun j : Fin n => j.1 ≤ k.1) = {k} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_singleton, hk0]
    push_cast; ring
  · -- `0 < k.1 = n - 1`
    have hkn : k.1 = n - 1 := by omega
    unfold ejpRate
    rw [cdf_eq_sum]
    have hfilt : (Finset.univ.filter fun j : Fin n => j.1 ≤ (⟨k.1 - 1, by omega⟩ : Fin n).1) =
        Finset.univ.erase k := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff,
        and_true]
      have hk_lt := k.2
      have hj_lt := j.2
      omega
    rw [hfilt]
    have hsum_er : (∑ j ∈ Finset.univ.erase k, (σ j).toReal) + (σ k).toReal = 1 := by
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ k), hsum_one]
    have hsub : ((k.1 - 1 + 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k.1 - 1 + 1 = n - 1)
    have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      exact_mod_cast (by omega : n - 1 + 1 = n)
    rw [hsub]
    linear_combination -(n : ℝ) * hsum_er + hn1
  · -- `k.1 = 0` and `n = 1`
    have hn1 : n = 1 := by omega
    subst hn1
    have hk0 : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    have hσ0 : (σ k).toReal = 1 := by
      rw [← hsum_one, Finset.sum_eq_single k]
      · intro j _ hj; exact (hj (Subsingleton.elim j k)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hσ0]; norm_num

/-- Measurability of `ejpGapStep`. -/
theorem measurable_ejpGapStep (n : ℕ) :
    Measurable (fun z : EJPState n × Fin n × ℝ => ejpGapStep z.1 z.2.1 z.2.2) := by
  have hpos_m : Measurable (fun d : EJPState n => ejpPositionsOfGaps d) :=
    measurable_pi_iff.mpr fun k => Finset.measurable_sum _ fun j _ => measurable_pi_apply j
  have hgaps_m : Measurable (fun t : Fin n → ℝ => ejpGapsOfPositions t) :=
    measurable_pi_iff.mpr fun j => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hupd_m : Measurable (fun z : EJPState n × Fin n × ℝ =>
      Function.update (ejpPositionsOfGaps z.1) z.2.1 (ejpPositionsOfGaps z.1 z.2.1 + z.2.2)) := by
    refine measurable_pi_iff.mpr fun k => ?_
    have hfun : (fun z : EJPState n × Fin n × ℝ =>
        Function.update (ejpPositionsOfGaps z.1) z.2.1 (ejpPositionsOfGaps z.1 z.2.1 + z.2.2) k) =
        fun z => if k = z.2.1 then ejpPositionsOfGaps z.1 k + z.2.2
          else ejpPositionsOfGaps z.1 k := by
      funext z
      by_cases hk : k = z.2.1
      · subst hk; simp
      · simp [hk]
    rw [hfun]
    exact Measurable.ite
      (measurableSet_eq_fun measurable_const (measurable_fst.comp measurable_snd))
      (((measurable_pi_apply k).comp (hpos_m.comp measurable_fst)).add
        (measurable_snd.comp measurable_snd))
      ((measurable_pi_apply k).comp (hpos_m.comp measurable_fst))
  exact hgaps_m.comp ((measurable_comp_sort n).comp hupd_m)

/-! ### Translation invariance and equivalence of sorted-jump and billiard-ball semantics -/

/-- Reconstructing positions from gaps recovers `t` up to adding `t 0`. -/
theorem ejpPositionsOfGaps_ejpGapsOfPositions {n : ℕ} (t : Fin n → ℝ) (k : Fin n) :
    ejpPositionsOfGaps (ejpGapsOfPositions t) k =
      t k - t ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) k.2⟩ := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.2
  have hmain : ∀ m : ℕ, ∀ hm : m < n,
      ejpPositionsOfGaps (ejpGapsOfPositions t) ⟨m, hm⟩ = t ⟨m, hm⟩ - t ⟨0, hn⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      unfold ejpPositionsOfGaps
      have hemp : Finset.univ.filter (fun j : Fin (n - 1) => j.1 < 0) = ∅ := by ext j; simp
      rw [hemp, Finset.sum_empty, sub_self]
    | succ m ih =>
      intro hm
      unfold ejpPositionsOfGaps
      have hm_lt : m < n - 1 := by omega
      let jm : Fin (n - 1) := ⟨m, hm_lt⟩
      have hfilt : (Finset.univ.filter fun j : Fin (n - 1) => j.1 < m + 1) =
          insert jm (Finset.univ.filter fun j : Fin (n - 1) => j.1 < m) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, jm]
        omega
      have hnot : jm ∉ Finset.univ.filter (fun j : Fin (n - 1) => j.1 < m) := by simp [jm]
      rw [hfilt, Finset.sum_insert hnot]
      have hih := ih (by omega)
      unfold ejpPositionsOfGaps at hih
      rw [hih, ejpGapsOfPositions]
      ring
  exact hmain k.1 k.2

/-- **Translation invariance of `(EJP)`** (`main.tex`, line 647): the gap vector after an `(EJP)`
step depends on the positions `t` only through `ejpGapsOfPositions t`. -/
theorem ejpGapsOfPositions_ejpStepPositions {n : ℕ} (t : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    ejpGapsOfPositions (ejpStepPositions t i x) = ejpGapStep (ejpGapsOfPositions t) i x := by
  let c := t ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.2⟩
  let t0 : Fin n → ℝ := ejpPositionsOfGaps (ejpGapsOfPositions t)
  have ht : ∀ k : Fin n, t k = c + t0 k := fun k => by
    dsimp only [t0, c]
    rw [ejpPositionsOfGaps_ejpGapsOfPositions]
    ring
  have hupd : Function.update t i (t i + x) =
      fun k => c + Function.update t0 i (t0 i + x) k := by
    funext k
    by_cases hk : k = i
    · subst hk; simp only [Function.update_self]; rw [ht k]; ring
    · simp only [Function.update_of_ne hk]; exact ht k
  have hstep : ejpStepPositions t i x = fun k => c + ejpStepPositions t0 i x k := by
    unfold ejpStepPositions
    rw [hupd]
    exact comp_sort_add_const c _
  funext j
  change ejpStepPositions t i x ⟨j.1 + 1, by omega⟩ - ejpStepPositions t i x ⟨j.1, by omega⟩ =
    ejpStepPositions t0 i x ⟨j.1 + 1, by omega⟩ - ejpStepPositions t0 i x ⟨j.1, by omega⟩
  rw [hstep]
  ring

/-- `cumGap d i₀ k = ejpPositionsOfGaps d k - ejpPositionsOfGaps d i₀` whenever `i₀.1 ≤ k.1`. -/
theorem cumGap_eq_sub_positions {n : ℕ} (d : EJPState n) {i₀ k : Fin n} (hik : i₀.1 ≤ k.1) :
    cumGap d i₀ k = ejpPositionsOfGaps d k - ejpPositionsOfGaps d i₀ := by
  unfold cumGap ejpPositionsOfGaps
  have hunion : (Finset.univ.filter fun j : Fin (n - 1) => j.1 < k.1) =
      (Finset.univ.filter fun j : Fin (n - 1) => j.1 < i₀.1) ∪
        (Finset.univ.filter fun j : Fin (n - 1) => i₀.1 ≤ j.1 ∧ j.1 < k.1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin (n - 1) => j.1 < i₀.1)
      (Finset.univ.filter fun j : Fin (n - 1) => i₀.1 ≤ j.1 ∧ j.1 < k.1) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  rw [hunion, Finset.sum_union hdisj]
  ring

/-- `cumGap d i₀ i₀ = 0`. -/
theorem cumGap_self {n : ℕ} (d : EJPState n) (i₀ : Fin n) : cumGap d i₀ i₀ = 0 := by
  rw [cumGap_eq_sub_positions d le_rfl, sub_self]

/-- `cumGap d i₀ (k + 1) = cumGap d i₀ k + d k` whenever `i₀ ≤ k` and `k + 1 < n`. -/
theorem cumGap_succ {n : ℕ} (d : EJPState n) {i₀ k : Fin n} (hik : i₀.1 ≤ k.1)
    (hk : k.1 + 1 < n) :
    cumGap d i₀ ⟨k.1 + 1, hk⟩ = cumGap d i₀ k + d ⟨k.1, by omega⟩ := by
  rw [cumGap_eq_sub_positions d (by dsimp only; omega), cumGap_eq_sub_positions d hik]
  have hdiff : ejpPositionsOfGaps d ⟨k.1 + 1, hk⟩ - ejpPositionsOfGaps d k = d ⟨k.1, by omega⟩ := by
    unfold ejpPositionsOfGaps
    have hfilt : (Finset.univ.filter fun j : Fin (n - 1) => j.1 < k.1 + 1) =
        insert ⟨k.1, by omega⟩ (Finset.univ.filter fun j : Fin (n - 1) => j.1 < k.1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨k.1, by omega⟩ : Fin (n - 1)) ∉
        Finset.univ.filter (fun j : Fin (n - 1) => j.1 < k.1) := by
      simp
    rw [hfilt, Finset.sum_insert hnot]
    ring
  linarith

/-- Characterization of `billiardActive d i₀ s = k` when `∀ j, 0 < d j` and `0 ≤ s`. -/
theorem billiardActive_eq_iff {n : ℕ} {d : EJPState n} (hd : ∀ j, 0 < d j) (i₀ k : Fin n)
    {s : ℝ} (hs : 0 ≤ s) :
    billiardActive d i₀ s = k ↔
      i₀.1 ≤ k.1 ∧ cumGap d i₀ k ≤ s ∧ ∀ h : k.1 + 1 < n, s < cumGap d i₀ ⟨k.1 + 1, h⟩ := by
  have hne : (Finset.univ.filter fun t : Fin n => i₀.1 ≤ t.1 ∧ cumGap d i₀ t ≤ s).Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, by rw [cumGap_self]; exact hs⟩⟩
  have hmono : ∀ a b : Fin n, i₀.1 ≤ a.1 → a.1 < b.1 → cumGap d i₀ a < cumGap d i₀ b := by
    intro a b hia hab
    rw [cumGap_eq_sub_positions d hia, cumGap_eq_sub_positions d (by omega)]
    have hsub : ejpPositionsOfGaps d b - ejpPositionsOfGaps d a =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => a.1 ≤ j.1 ∧ j.1 < b.1), d j := by
      rw [← cumGap_eq_sub_positions d (le_of_lt hab)]; rfl
    have hpos : 0 < ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => a.1 ≤ j.1 ∧ j.1 < b.1), d j :=
      Finset.sum_pos (fun j _ => hd j)
        ⟨⟨a.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hab⟩⟩
    linarith
  unfold billiardActive
  simp only [hne, ↓reduceDIte]
  constructor
  · intro h
    have hmem := Finset.max'_mem _ hne
    rw [h] at hmem
    obtain ⟨hik, hle⟩ := (Finset.mem_filter.mp hmem).2
    refine ⟨hik, hle, fun hk1 => ?_⟩
    by_contra hnot
    have hmem' : (⟨k.1 + 1, hk1⟩ : Fin n) ∈
        Finset.univ.filter (fun t : Fin n => i₀.1 ≤ t.1 ∧ cumGap d i₀ t ≤ s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, not_lt.mp hnot⟩
    have hle' := Finset.le_max' _ _ hmem'
    rw [h] at hle'
    have : k.1 + 1 ≤ k.1 := hle'
    omega
  · rintro ⟨hik, hle, hlt⟩
    apply le_antisymm
    · refine Finset.max'_le _ hne _ fun t ht => ?_
      obtain ⟨hit, htle⟩ := (Finset.mem_filter.mp ht).2
      by_contra hgt
      have hkt : k.1 + 1 ≤ t.1 := by have : ¬ t.1 ≤ k.1 := hgt; omega
      have hk1 : k.1 + 1 < n := by omega
      have h1 : s < cumGap d i₀ ⟨k.1 + 1, hk1⟩ := hlt hk1
      rcases eq_or_lt_of_le hkt with heq | hlt'
      · have hteq : t = ⟨k.1 + 1, hk1⟩ := Fin.ext heq.symm
        rw [hteq] at htle; linarith
      · have h2 := hmono ⟨k.1 + 1, hk1⟩ t (by dsimp only; omega) hlt'
        linarith
    · exact Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik, hle⟩)

/-- **Equivalence of sorted-jump and billiard-ball semantics** (`main.tex`, line 662):
for any `d` with `∀ j, 0 < d j`, any starting ball `i₀ : Fin n`, and any distance `s ≥ 0`,
`billiardState d i₀ s = ejpGapStep d i₀ s`. -/
theorem billiardState_eq_ejpGapStep {n : ℕ} {d : EJPState n} (hd : ∀ j, 0 < d j)
    (i₀ : Fin n) {s : ℝ} (hs : 0 ≤ s) :
    billiardState d i₀ s = ejpGapStep d i₀ s := by
  set k := billiardActive d i₀ s with hk_def
  obtain ⟨hik, hlo, hhi⟩ := (billiardActive_eq_iff hd i₀ k hs).mp hk_def.symm
  let t := ejpPositionsOfGaps d
  have ht_mono : Monotone t := by
    intro a b hab
    have hdiff := cumGap_eq_sub_positions d hab
    have hnn : 0 ≤ cumGap d a b := Finset.sum_nonneg fun j _ => le_of_lt (hd j)
    linarith
  have ht_diff : ∀ j : Fin (n - 1), t ⟨j.1 + 1, by omega⟩ - t ⟨j.1, by omega⟩ = d j := fun j => by
    have h := cumGap_succ d (i₀ := ⟨j.1, by omega⟩) (k := ⟨j.1, by omega⟩) le_rfl
      (by dsimp only; omega)
    rw [cumGap_self, zero_add,
      cumGap_eq_sub_positions d (i₀ := ⟨j.1, by omega⟩) (k := ⟨j.1 + 1, by omega⟩)
        (by dsimp only; omega)] at h
    exact h
  let δ := s - cumGap d i₀ k
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr hlo
  have hδ_pos : t i₀ + s = t k + δ := by
    have hcg := cumGap_eq_sub_positions d hik
    dsimp only [δ, t]
    linarith
  have hδ_lt : ∀ h : k.1 + 1 < n, t k + δ < t ⟨k.1 + 1, h⟩ := fun h => by
    have hcg := cumGap_eq_sub_positions d (i₀ := i₀) (k := ⟨k.1 + 1, h⟩) (by dsimp only; omega)
    have h1 := hhi h
    rw [← hδ_pos]
    dsimp only [t] at hcg ⊢
    linarith
  -- Construct the explicit sorting permutation `π` shifting `i₀` up to `k`
  let π : Equiv.Perm (Fin n) :=
    { toFun := fun j =>
        if j.1 < i₀.1 then j
        else if hjk : j.1 < k.1 then ⟨j.1 + 1, by omega⟩
        else if j.1 = k.1 then i₀
        else j
      invFun := fun j =>
        if j.1 < i₀.1 then j
        else if j.1 = i₀.1 then k
        else if j.1 ≤ k.1 then ⟨j.1 - 1, by omega⟩
        else j
      left_inv := fun j => by
        by_cases h1 : j.1 < i₀.1
        · simp only [h1, ↓reduceIte]
        · by_cases h2 : j.1 < k.1
          · have h3 : ¬ j.1 + 1 < i₀.1 := by omega
            have h4 : j.1 + 1 ≠ i₀.1 := by omega
            have h5 : j.1 + 1 ≤ k.1 := by omega
            simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
            simp only [h3, h4, h5, ↓reduceIte]
            exact Fin.ext (by dsimp only; omega)
          · by_cases h3 : j.1 = k.1
            · have h4 : ¬ i₀.1 < i₀.1 := lt_irrefl _
              simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
              simp only [h3, ↓reduceIte]
              simp only [h4, ↓reduceIte]
              exact Fin.ext h3.symm
            · have h4 : ¬ j.1 = i₀.1 := by omega
              have h5 : ¬ j.1 ≤ k.1 := by omega
              simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
              simp only [h4, h5, ↓reduceIte]
      right_inv := fun j => by
        by_cases h1 : j.1 < i₀.1
        · simp only [h1, ↓reduceIte]
        · by_cases h2 : j.1 = i₀.1
          · have h3 : ¬ k.1 < i₀.1 := by omega
            have h4 : ¬ k.1 < k.1 := lt_irrefl _
            simp only [h1, ↓reduceIte]
            simp only [h2, ↓reduceIte]
            simp only [h3, h4, ↓reduceDIte, ↓reduceIte]
            exact Fin.ext h2.symm
          · by_cases h3 : j.1 ≤ k.1
            · have h4 : ¬ j.1 - 1 < i₀.1 := by omega
              have h5 : j.1 - 1 < k.1 := by omega
              simp only [h1, h2, h3, ↓reduceIte]
              simp only [h4, h5, ↓reduceDIte, ↓reduceIte]
              exact Fin.ext (by dsimp only; omega)
            · have h4 : ¬ j.1 < k.1 := by omega
              have h5 : j.1 ≠ k.1 := by omega
              simp only [h1, h2, h3, ↓reduceIte]
              simp only [h4, h5, ↓reduceDIte, ↓reduceIte] }
  let u := Function.update t i₀ (t i₀ + s)
  have huπ : ∀ j : Fin n, u (π j) =
      if j.1 < i₀.1 then t j
      else if hjk : j.1 < k.1 then t ⟨j.1 + 1, by omega⟩
      else if j.1 = k.1 then t k + δ
      else t j := by
    intro j
    dsimp only [u, π, Equiv.coe_fn_mk]
    split_ifs with h1 h2 h3
    · exact Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega) _ _
    · exact Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega) _ _
    · rw [Function.update_self, hδ_pos]
    · exact Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega) _ _
  have huπ_mono : Monotone (u ∘ π) := by
    intro a b hab
    have hab' : a.1 ≤ b.1 := hab
    dsimp only [Function.comp_apply]
    rw [huπ a, huπ b]
    split_ifs
    all_goals first
      | omega
      | exact ht_mono hab
      | exact ht_mono (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
      | (have h1 : t a ≤ t k := ht_mono (Fin.le_iff_val_le_val.mpr (by omega)); linarith)
      | (have h1 : t ⟨a.1 + 1, by omega⟩ ≤ t k :=
           ht_mono (Fin.le_iff_val_le_val.mpr (by dsimp only; omega)); linarith)
      | (have hk1 : k.1 + 1 < n := by omega
         have h1 : t k + δ < t ⟨k.1 + 1, hk1⟩ := hδ_lt hk1
         have h2 : t ⟨k.1 + 1, hk1⟩ ≤ t b :=
           ht_mono (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
         linarith)
  have hsort : ejpStepPositions t i₀ s = u ∘ π := by
    unfold ejpStepPositions
    have h := Tuple.comp_perm_comp_sort_eq_comp_sort (f := u) (σ := π)
    rw [Tuple.sort_eq_refl_iff_monotone.mpr huπ_mono] at h
    exact h.symm
  funext j
  unfold ejpGapStep ejpGapsOfPositions billiardState
  change (if j.1 + 1 < i₀.1 then d j
    else if j.1 + 1 = i₀.1 then
      if hlt : i₀.1 < k.1 then d j + d ⟨i₀.1, by omega⟩ else d j + δ
    else if hjk : j.1 + 1 < k.1 then d ⟨j.1 + 1, by omega⟩
    else if j.1 + 1 = k.1 then δ
    else if j.1 = k.1 then d j - δ
    else d j) =
    ejpStepPositions t i₀ s ⟨j.1 + 1, by omega⟩ - ejpStepPositions t i₀ s ⟨j.1, by omega⟩
  rw [hsort]
  dsimp only [Function.comp_apply]
  rw [huπ ⟨j.1 + 1, by omega⟩, huπ ⟨j.1, by omega⟩]
  dsimp only
  split_ifs
  all_goals first
    | omega
    | exact (ht_diff j).symm
    | exact (ht_diff ⟨j.1 + 1, by omega⟩).symm
    | (have h1 := ht_diff j
       have h2 := ht_diff ⟨i₀.1, by omega⟩
       have he1 : t ⟨j.1 + 1, by omega⟩ = t ⟨i₀.1, by omega⟩ :=
         congrArg t (Fin.ext (by dsimp only; omega))
       have he2 : t ⟨i₀.1 + 1, by omega⟩ = t ⟨j.1 + 1 + 1, by omega⟩ :=
         congrArg t (Fin.ext (by dsimp only; omega))
       linarith)
    | (have h1 := ht_diff j
       have he1 : t ⟨j.1 + 1, by omega⟩ = t k := congrArg t (Fin.ext (by dsimp only; omega))
       linarith)
    | (have h1 := ht_diff j
       have he1 : t ⟨j.1, by omega⟩ = t k := congrArg t (Fin.ext (by dsimp only; omega))
       linarith)

/-! ### Exponential Tonelli identity and elementary 1D integrals -/

/-- For any measurable `F : ℝ → ℝ≥0∞`,
`∫⁻ x, (∫⁻ s in Ico 0 x, F s ∂volume) ∂(expMeasure 1) = ∫⁻ s in Ioi 0, F s * ofReal(exp(-s))`. -/
theorem lintegral_Ico_expMeasure_one {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, (∫⁻ s in Ico 0 x, F s ∂volume) ∂(expMeasure 1)) =
      ∫⁻ s in Ioi (0 : ℝ), F s * ENNReal.ofReal (Real.exp (-s)) ∂volume := by
  have hpdf_m : Measurable (exponentialPDF (1 : ℝ)) :=
    (measurable_exponentialPDFReal 1).ennreal_ofReal
  rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi 1,
    lintegral_withDensity_eq_lintegral_mul₀ hpdf_m.aemeasurable]
  · have hstep1 :
        (∫⁻ x in Ioi (0 : ℝ), exponentialPDF 1 x * ∫⁻ s in Ico 0 x, F s ∂volume ∂volume) =
          ∫⁻ x in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
            (if s < x then F s * ENNReal.ofReal (Real.exp (-x)) else 0) ∂volume ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [exponentialPDF_of_nonneg (le_of_lt hx), one_mul, one_mul,
        ← lintegral_const_mul _ hF, ← lintegral_indicator measurableSet_Ico,
        ← lintegral_indicator measurableSet_Ioi]
      have hae : Set.indicator (Ico (0 : ℝ) x) (fun s => ENNReal.ofReal (Real.exp (-x)) * F s) =ᵐ[
          volume]
          Set.indicator (Ioi (0 : ℝ))
            (fun s => if s < x then F s * ENNReal.ofReal (Real.exp (-x)) else 0) := by
        have hnull : (volume : Measure ℝ) {(0 : ℝ)} = 0 := Real.volume_singleton
        filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs
        have hs0 : s ≠ 0 := hs
        by_cases hgt : 0 < s
        · by_cases hsx : s < x
          · simp [hgt, le_of_lt hgt, hsx, mul_comm]
          · simp [hgt, le_of_lt hgt, hsx]
        · have hlt : s < 0 := lt_of_le_of_ne (not_lt.mp hgt) hs0
          simp [hgt, not_le.mpr hlt]
      exact lintegral_congr_ae hae
    simp only [Pi.mul_apply]
    rw [hstep1, lintegral_lintegral_swap]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have heq : (∫⁻ x in Ioi (0 : ℝ),
            (if s < x then F s * ENNReal.ofReal (Real.exp (-x)) else 0) ∂volume) =
          F s * ∫⁻ x in Ioi s, exponentialPDF 1 x ∂volume := by
        rw [← lintegral_const_mul _ hpdf_m,
          ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun x => ?_
        by_cases hsx : s < x
        · have hx0 : 0 < x := lt_trans hs hsx
          simp [hsx, hx0, exponentialPDF_of_nonneg (le_of_lt hx0)]
        · by_cases hx0 : 0 < x <;> simp [hsx, hx0]
      rw [heq]
      congr 1
      have htail : ∫⁻ x in Ioi s, exponentialPDF 1 x ∂volume = expMeasure 1 (Ioi s) := by
        rw [TauCeti.Probability.expMeasure_eq_withDensity 1, withDensity_apply _ measurableSet_Ioi]
      rw [htail, TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one]
      simp [le_of_lt hs]
    · refine (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
        ((hF.comp measurable_snd).mul
          ((Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal.comp measurable_fst))
        measurable_const).aemeasurable
  · -- Measurability of `x ↦ ∫⁻ s in Ico 0 x, F s`
    have hrew : (fun x : ℝ => ∫⁻ s in Ico 0 x, F s ∂volume) =
        fun x => ∫⁻ s, (if 0 ≤ s ∧ s < x then F s else 0) ∂volume := by
      funext x
      rw [← lintegral_indicator measurableSet_Ico]
      refine lintegral_congr fun s => ?_
      by_cases h : 0 ≤ s ∧ s < x <;> simp [h]
    rw [hrew]
    exact (Measurable.lintegral_prod_right
      (Measurable.ite
        ((measurableSet_le measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd measurable_fst))
        (hF.comp measurable_snd) measurable_const)).aemeasurable

/-- Same identity expressed as `∫⁻ s, F s ∂(expMeasure 1)`. -/
theorem lintegral_Ico_expMeasure_one_eq_exp {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, (∫⁻ s in Ico 0 x, F s ∂volume) ∂(expMeasure 1)) = ∫⁻ s, F s ∂(expMeasure 1) := by
  have hpdf_m : Measurable (exponentialPDF (1 : ℝ)) :=
    (measurable_exponentialPDFReal 1).ennreal_ofReal
  rw [lintegral_Ico_expMeasure_one hF,
    TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi 1,
    lintegral_withDensity_eq_lintegral_mul₀ hpdf_m.aemeasurable hF.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  rw [Pi.mul_apply, exponentialPDF_of_nonneg (le_of_lt hs), one_mul, one_mul, mul_comm]

/-- Elementary integral: `c * ∫⁻ u in Ioi 0, ofReal(exp(-(n * c * u))) = (n : ℝ≥0∞)⁻¹` when `n > 0`
and `0 < c`. -/
theorem lintegral_exp_Ioi_mul_eq {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal c * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((n : ℝ) * c * u))) ∂volume =
      (n : ℝ≥0∞)⁻¹ := by
  have hnc : 0 < (n : ℝ) * c := mul_pos (Nat.cast_pos.mpr hn) hc
  have hpdf : ∫⁻ u in Ioi (0 : ℝ), exponentialPDF ((n : ℝ) * c) u ∂volume = 1 := by
    have h1 := TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi ((n : ℝ) * c)
    have : IsProbabilityMeasure (expMeasure ((n : ℝ) * c)) := isProbabilityMeasure_expMeasure hnc
    have h2 : expMeasure ((n : ℝ) * c) Set.univ = 1 := measure_univ
    rw [h1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h2
    exact h2
  have hrew : ∫⁻ u in Ioi (0 : ℝ), exponentialPDF ((n : ℝ) * c) u ∂volume =
      ENNReal.ofReal ((n : ℝ) * c) *
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((n : ℝ) * c * u))) ∂volume := by
    have hm : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp (-((n : ℝ) * c * u)))) :=
      (Real.continuous_exp.comp
        (continuous_neg.comp (continuous_const.mul continuous_id))).measurable.ennreal_ofReal
    rw [← lintegral_const_mul _ hm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [exponentialPDF_of_nonneg (le_of_lt hu), ENNReal.ofReal_mul (le_of_lt hnc)]
  rw [hrew, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, mul_assoc] at hpdf
  have hn_ne0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn_top : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  calc
    ENNReal.ofReal c * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((n : ℝ) * c * u))) ∂volume
      = (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * (ENNReal.ofReal c *
          ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((n : ℝ) * c * u))) ∂volume)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hn_ne0 hn_top, one_mul]
    _ = (n : ℝ≥0∞)⁻¹ * 1 := by rw [hpdf]
    _ = (n : ℝ≥0∞)⁻¹ := mul_one _

/-- Elementary integral on `(0, a)`: for `n > 0`, `c ≥ 0`, `a > 0`,
`ofReal c * ∫⁻ u in Ioo 0 a, ofReal(exp(-(n * c * u))) = (n : ℝ≥0∞)⁻¹ * ofReal(1 - exp(-n*c*a))`. -/
theorem lintegral_exp_Ioo_mul_eq {n : ℕ} (hn : 0 < n) {c a : ℝ} (hc : 0 ≤ c) (ha : 0 < a) :
    ENNReal.ofReal c * ∫⁻ u in Ioo (0 : ℝ) a,
      ENNReal.ofReal (Real.exp (-((n : ℝ) * c * u))) ∂volume =
      (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1 - Real.exp (-((n : ℝ) * c * a))) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · have hnc : 0 < (n : ℝ) * c := mul_pos (Nat.cast_pos.mpr hn) hc_pos
    have hcdf := lintegral_exponentialPDF_eq_antiDeriv hnc a
    have hsplit : ∫⁻ u in Iic a, exponentialPDF ((n : ℝ) * c) u ∂volume =
        ∫⁻ u in Ioo (0 : ℝ) a, exponentialPDF ((n : ℝ) * c) u ∂volume := by
      have hae : (Iic a : Set ℝ) =ᵐ[volume] Iic (0 : ℝ) ∪ Ioo (0 : ℝ) a := by
        have hnull : (volume : Measure ℝ) {a} = 0 := Real.volume_singleton
        filter_upwards [compl_mem_ae_iff.mpr hnull] with u hu
        have hua : u ≠ a := hu
        simp only [mem_Iic, mem_union, mem_Ioo]
        constructor
        · intro hle
          by_cases h0 : u ≤ 0
          · exact Or.inl h0
          · exact Or.inr ⟨not_le.mp h0, lt_of_le_of_ne hle hua⟩
        · rintro (h0 | ⟨_, hlt⟩)
          · exact h0.trans (le_of_lt ha)
          · exact le_of_lt hlt
      rw [setLIntegral_congr hae, lintegral_union measurableSet_Ioo
        (Set.disjoint_left.mpr fun u h1 h2 => not_lt.mpr h1 h2.1)]
      have hzero : ∫⁻ u in Iic (0 : ℝ), exponentialPDF ((n : ℝ) * c) u ∂volume = 0 := by
        have hIio : (Iic (0 : ℝ) : Set ℝ) =ᵐ[volume] Iio (0 : ℝ) := by
          filter_upwards [compl_mem_ae_iff.mpr Real.volume_singleton] with u hu
          simp only [mem_Iic, mem_Iio]
          exact ⟨fun h => lt_of_le_of_ne h hu, le_of_lt⟩
        rw [setLIntegral_congr hIio]
        exact lintegral_exponentialPDF_of_nonpos le_rfl
      rw [hzero, zero_add]
    rw [hsplit] at hcdf
    simp only [le_of_lt ha, ↓reduceIte] at hcdf
    have hrew : ∫⁻ u in Ioo (0 : ℝ) a, exponentialPDF ((n : ℝ) * c) u ∂volume =
        ENNReal.ofReal ((n : ℝ) * c) *
          ∫⁻ u in Ioo (0 : ℝ) a, ENNReal.ofReal (Real.exp (-((n : ℝ) * c * u))) ∂volume := by
      have hm : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp (-((n : ℝ) * c * u)))) :=
        (Real.continuous_exp.comp
          (continuous_neg.comp (continuous_const.mul continuous_id))).measurable.ennreal_ofReal
      rw [← lintegral_const_mul _ hm]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      rw [exponentialPDF_of_nonneg (le_of_lt hu.1), ENNReal.ofReal_mul (le_of_lt hnc)]
    rw [hrew, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, mul_assoc] at hcdf
    have hn_ne0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hn_top : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
    calc
      ENNReal.ofReal c *
          ∫⁻ u in Ioo (0 : ℝ) a, ENNReal.ofReal (Real.exp (-((n : ℝ) * c * u))) ∂volume
        = (n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * (ENNReal.ofReal c *
            ∫⁻ u in Ioo (0 : ℝ) a, ENNReal.ofReal (Real.exp (-((n : ℝ) * c * u))) ∂volume)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hn_ne0 hn_top, one_mul]
      _ = (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1 - Real.exp (-((n : ℝ) * c * a))) := by rw [hcdf]

/-! ### Volume-preserving coordinate maps for the intensity calculation -/

/-- For `i₀ < i`, the coordinate-shift change of variables `(d, u) ↦ (d₀, v)` on
`EJPState n × ℝ` preserves Lebesgue measure `volume.prod volume`. -/
def invMapLt {n : ℕ} (i₀ i : Fin n) (h : i₀.1 < i.1) (p : EJPState n × ℝ) :
    EJPState n × ℝ :=
  let d := p.1
  let u := p.2
  (fun j : Fin (n - 1) =>
    if j.1 + 1 = i₀.1 then d j - u
    else if j.1 = i₀.1 then u
    else if h1 : i₀.1 < j.1 ∧ j.1 < i.1 then d ⟨j.1 - 1, by omega⟩
    else if j.1 = i.1 then d j + d ⟨i.1 - 1, by omega⟩
    else d j,
   d ⟨i.1 - 1, by omega⟩)

/-- Explicit inverse of `invMapLt`: `(d₀, v) ↦ (d, u)`. -/
def fwdMapLt {n : ℕ} (i₀ i : Fin n) (h : i₀.1 < i.1) (q : EJPState n × ℝ) :
    EJPState n × ℝ :=
  let d₀ := q.1
  let v := q.2
  (fun j : Fin (n - 1) =>
    if j.1 + 1 = i₀.1 then d₀ j + d₀ ⟨i₀.1, by omega⟩
    else if h1 : i₀.1 ≤ j.1 ∧ j.1 + 1 < i.1 then d₀ ⟨j.1 + 1, by omega⟩
    else if j.1 + 1 = i.1 then v
    else if j.1 = i.1 then d₀ j - v
    else d₀ j,
   d₀ ⟨i₀.1, by omega⟩)

theorem measurable_invMapLt {n : ℕ} (i₀ i : Fin n) (h : i₀.1 < i.1) :
    Measurable (invMapLt i₀ i h) := by
  refine Measurable.prodMk (measurable_pi_iff.mpr fun j => ?_)
    ((measurable_pi_apply _).comp measurable_fst)
  change Measurable fun p : EJPState n × ℝ =>
    if j.1 + 1 = i₀.1 then p.1 j - p.2
    else if j.1 = i₀.1 then p.2
    else if h1 : i₀.1 < j.1 ∧ j.1 < i.1 then p.1 ⟨j.1 - 1, by omega⟩
    else if j.1 = i.1 then p.1 j + p.1 ⟨i.1 - 1, by omega⟩
    else p.1 j
  split_ifs
  · exact ((measurable_pi_apply j).comp measurable_fst).sub measurable_snd
  · exact measurable_snd
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact ((measurable_pi_apply j).comp measurable_fst).add
      ((measurable_pi_apply _).comp measurable_fst)
  · exact (measurable_pi_apply j).comp measurable_fst

theorem measurable_fwdMapLt {n : ℕ} (i₀ i : Fin n) (h : i₀.1 < i.1) :
    Measurable (fwdMapLt i₀ i h) := by
  refine Measurable.prodMk (measurable_pi_iff.mpr fun j => ?_)
    ((measurable_pi_apply _).comp measurable_fst)
  change Measurable fun q : EJPState n × ℝ =>
    if j.1 + 1 = i₀.1 then q.1 j + q.1 ⟨i₀.1, by omega⟩
    else if h1 : i₀.1 ≤ j.1 ∧ j.1 + 1 < i.1 then q.1 ⟨j.1 + 1, by omega⟩
    else if j.1 + 1 = i.1 then q.2
    else if j.1 = i.1 then q.1 j - q.2
    else q.1 j
  split_ifs
  · exact ((measurable_pi_apply j).comp measurable_fst).add
      ((measurable_pi_apply _).comp measurable_fst)
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact measurable_snd
  · exact ((measurable_pi_apply j).comp measurable_fst).sub measurable_snd
  · exact (measurable_pi_apply j).comp measurable_fst

theorem fwdMapLt_invMapLt {n : ℕ} (i₀ i : Fin n) (h : i₀.1 < i.1) (p : EJPState n × ℝ) :
    fwdMapLt i₀ i h (invMapLt i₀ i h p) = p := by
  rcases p with ⟨d, u⟩
  apply Prod.ext
  · funext j
    dsimp only [fwdMapLt, invMapLt]
    split_ifs
    all_goals first
      | omega
      | exact congrArg d (Fin.ext (by dsimp only; omega))
      | ring
  · dsimp only [fwdMapLt, invMapLt]
    split_ifs <;> first | omega | rfl

theorem invMapLt_fwdMapLt {n : ℕ} (i₀ i : Fin n) (h : i₀.1 < i.1) (q : EJPState n × ℝ) :
    invMapLt i₀ i h (fwdMapLt i₀ i h q) = q := by
  rcases q with ⟨d₀, v⟩
  apply Prod.ext
  · funext j
    dsimp only [invMapLt, fwdMapLt]
    split_ifs
    all_goals first
      | omega
      | exact congrArg d₀ (Fin.ext (by dsimp only; omega))
      | ring
  · dsimp only [invMapLt, fwdMapLt]
    split_ifs <;> first | omega | rfl

/-- `invMapLt i₀ i h` preserves Lebesgue measure `volume.prod volume` on `EJPState n × ℝ`. -/
theorem measurePreserving_invMapLt {n : ℕ} (i₀ i : Fin n) (h : i₀.1 < i.1) :
    MeasurePreserving (invMapLt i₀ i h)
      ((volume : Measure (EJPState n)).prod (volume : Measure ℝ))
      ((volume : Measure (EJPState n)).prod (volume : Measure ℝ)) := by
  -- Factor `invMapLt = mapC ∘ mapB ∘ mapA` where:
  -- `mapA`: shear coordinate `i` by `+ d (i - 1)` (if `i < n - 1`)
  -- `mapB`: translate coordinate `i₀ - 1` by `- u` (if `0 < i₀`)
  -- `mapC`: pure coordinate permutation on `Option (Fin (n - 1))`
  let mapA : EJPState n × ℝ → EJPState n × ℝ := fun p =>
    (fun j => if j.1 = i.1 then p.1 j + p.1 ⟨i.1 - 1, by omega⟩ else p.1 j, p.2)
  let mapB : EJPState n × ℝ → EJPState n × ℝ := fun p =>
    (fun j => if j.1 + 1 = i₀.1 then p.1 j - p.2 else p.1 j, p.2)
  let mapC : EJPState n × ℝ → EJPState n × ℝ := fun p =>
    (fun j =>
      if j.1 = i₀.1 then p.2
      else if h1 : i₀.1 < j.1 ∧ j.1 < i.1 then p.1 ⟨j.1 - 1, by omega⟩
      else p.1 j,
     p.1 ⟨i.1 - 1, by omega⟩)
  have hcomp : invMapLt i₀ i h = mapC ∘ mapB ∘ mapA := by
    funext ⟨d, u⟩
    apply Prod.ext
    · funext j
      dsimp only [Function.comp_apply, invMapLt, mapA, mapB, mapC]
      split_ifs <;> first | omega | rfl
    · dsimp only [Function.comp_apply, invMapLt, mapA, mapB, mapC]
      split_ifs <;> first | omega | rfl
  rw [hcomp]
  -- 1. `mapA` is volume-preserving
  have hA : MeasurePreserving mapA
      ((volume : Measure (EJPState n)).prod volume) ((volume : Measure (EJPState n)).prod volume)
        := by
    by_cases hi_lt : i.1 < n - 1
    · -- Coordinate `i` exists in `Fin (n - 1)`, so `mapA = Prod.map shearI id`
      let shearI : EJPState n → EJPState n := fun d j =>
        if j.1 = i.1 then d j + d ⟨i.1 - 1, by omega⟩ else d j
      have hshear : MeasurePreserving shearI (volume : Measure (EJPState n)) volume := by
        -- Split `Fin (n - 1)` at `⟨i.1, hi_lt⟩`
        have hn2 : 1 ≤ n - 1 := by omega
        let m := n - 2
        have hm : m + 1 = n - 1 := by omega
        let eFin : Fin (m + 1) ≃ Fin (n - 1) := finCongr hm
        let e0 : (Fin (n - 1) → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
          MeasurableEquiv.piCongrLeft (fun _ => ℝ) eFin.symm
        have he0 : MeasurePreserving e0 volume volume :=
          ⟨e0.measurable, Measure.pi_map_piCongrLeft eFin.symm (fun _ => (volume : Measure ℝ))⟩
        let idx : Fin (m + 1) := eFin.symm ⟨i.1, hi_lt⟩
        let idxPrev : Fin (m + 1) := eFin.symm ⟨i.1 - 1, by omega⟩
        have hne_idx : idx ≠ idxPrev := by
          intro heq
          have := congrArg Fin.val (eFin.symm.injective heq)
          dsimp at this; omega
        obtain ⟨jPrev, hjPrev⟩ := Fin.exists_succAbove_eq hne_idx.symm
        let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) idx
        have he1 := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) idx
        have hg : MeasurePreserving (fun q : ℝ × (Fin m → ℝ) => (q.1 + q.2 jPrev, q.2))
            ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
          measurePreserving_shear_left (ν := (volume : Measure (Fin m → ℝ)))
            (measurable_pi_apply jPrev)
        have htot : MeasurePreserving
            (e0.symm ∘ e1.symm ∘ (fun q : ℝ × (Fin m → ℝ) => (q.1 + q.2 jPrev, q.2)) ∘ e1 ∘ e0)
            volume volume :=
          he0.symm.comp (he1.symm.comp (hg.comp (he1.comp he0)))
        have hfun : (e0.symm ∘ e1.symm ∘ (fun q : ℝ × (Fin m → ℝ) => (q.1 + q.2 jPrev, q.2)) ∘
            e1 ∘ e0) = shearI := by
          funext d j
          dsimp only [Function.comp_apply, shearI]
          have he0_symm : ∀ (w : Fin (m + 1) →
            ℝ) (k : Fin (n - 1)), e0.symm w k = w (eFin.symm k) :=
            fun w k => by simp [e0, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
          have he0_fwd : ∀ (w : Fin (n - 1) → ℝ) (k : Fin (m + 1)), e0 w k = w (eFin k) :=
            fun w k => by simp [e0, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
          rw [he0_symm]
          by_cases hji : j.1 = i.1
          · have hjeq : eFin.symm j = idx := by
              apply eFin.injective
              simp only [Equiv.apply_symm_apply, idx]
              exact Fin.ext hji
            simp only [hji, ↓reduceIte, hjeq, e1, MeasurableEquiv.piFinSuccAbove_symm_apply,
              MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_apply,
              Fin.insertNthEquiv_symm_apply, Fin.insertNth_apply_same, Fin.removeNth_apply]
            rw [he0_fwd, he0_fwd, hjPrev]
            simp only [idx, idxPrev, Equiv.apply_symm_apply]
            congr 1; exact congrArg d (Fin.ext hji.symm)
          · have hjne : eFin.symm j ≠ idx := by
              intro hEq
              have := congrArg Fin.val (eFin.symm.injective hEq)
              exact hji this
            obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hjne
            simp only [hji, ↓reduceIte, ← hr, e1, MeasurableEquiv.piFinSuccAbove_symm_apply,
              MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_apply,
              Fin.insertNthEquiv_symm_apply, Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
            rw [he0_fwd, hr, Equiv.apply_symm_apply]
        rwa [hfun] at htot
      exact hshear.prod (MeasurePreserving.id volume)
    · have hid : mapA = id := by
        funext ⟨d, u⟩; apply Prod.ext
        · funext j; dsimp only [mapA]
          have hne : j.1 ≠ i.1 := by have := j.2; omega
          simp [hne]
        · rfl
      rw [hid]; exact MeasurePreserving.id _
  -- 2. `mapB` is volume-preserving (horizontal translation in `d` for fixed `u`)
  have hB : MeasurePreserving mapB
      ((volume : Measure (EJPState n)).prod volume) ((volume : Measure (EJPState n)).prod volume)
        := by
    have hmeasB : Measurable mapB :=
      Measurable.prodMk (measurable_pi_iff.mpr fun j => by
        change Measurable fun p : EJPState n × ℝ => if j.1 + 1 = i₀.1 then p.1 j - p.2 else p.1 j
        split_ifs
        · exact ((measurable_pi_apply j).comp measurable_fst).sub measurable_snd
        · exact (measurable_pi_apply j).comp measurable_fst) measurable_snd
    refine ⟨hmeasB, ?_⟩
    ext E hE
    rw [Measure.map_apply hmeasB hE, Measure.prod_apply_symm (hmeasB hE),
      Measure.prod_apply_symm hE]
    refine lintegral_congr fun u => ?_
    let v : EJPState n := fun j => if j.1 + 1 = i₀.1 then -u else 0
    have hsec : (fun d : EJPState n => (d, u)) ⁻¹' (mapB ⁻¹' E) =
        (· + v) ⁻¹' ((fun d : EJPState n => (d, u)) ⁻¹' E) := by
      ext d
      simp only [mem_preimage, mapB]
      have hdv : (fun j : Fin (n - 1) => if j.1 + 1 = i₀.1 then d j - u else d j) = d + v := by
        funext j; dsimp only [v, Pi.add_apply]; split_ifs <;> ring
      rw [hdv]
    rw [hsec, measure_preimage_add_right]
  -- 3. `mapC` is volume-preserving (pure coordinate permutation on `Option (Fin (n - 1))`)
  have hC : MeasurePreserving mapC
      ((volume : Measure (EJPState n)).prod volume) ((volume : Measure (EJPState n)).prod volume)
        := by
    -- Equivalence `(EJPState n × ℝ) ≃ᵐ (Option (Fin (n - 1)) → ℝ)`
    let eOpt : (EJPState n × ℝ) ≃ᵐ (Option (Fin (n - 1)) → ℝ) :=
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin (n - 1)) => ℝ)).symm
    have heOpt : MeasurePreserving eOpt
        ((volume : Measure (EJPState n)).prod volume)
        (volume : Measure (Option (Fin (n - 1)) → ℝ)) :=
      ⟨eOpt.measurable,
        Measure.pi_map_piOptionEquivProd (fun _ : Option (Fin (n - 1)) => (volume : Measure ℝ))⟩
    -- Permutation `ρ` on `Option (Fin (n - 1))`
    let ρ : Equiv.Perm (Option (Fin (n - 1))) :=
      { toFun := fun o => match o with
          | none => some ⟨i.1 - 1, by omega⟩
          | some j =>
            if j.1 = i₀.1 then none
            else if h1 : i₀.1 < j.1 ∧ j.1 < i.1 then some ⟨j.1 - 1, by omega⟩
            else some j
        invFun := fun o => match o with
          | none => some ⟨i₀.1, by omega⟩
          | some j =>
            if h1 : i₀.1 ≤ j.1 ∧ j.1 + 1 < i.1 then some ⟨j.1 + 1, by omega⟩
            else if j.1 + 1 = i.1 then none
            else some j
        left_inv := fun o => by
          cases o with
          | none =>
            dsimp only
            split_ifs <;> first | omega | rfl
          | some j =>
            dsimp only
            split_ifs <;> dsimp only <;> (try split_ifs)
              <;> first | omega | (congr 1; exact Fin.ext (by dsimp only; omega)) | rfl
        right_inv := fun o => by
          cases o with
          | none => simp
          | some j =>
            dsimp only
            split_ifs <;> dsimp only <;> (try split_ifs)
              <;> first | omega | (congr 1; exact Fin.ext (by dsimp only; omega)) | rfl }
    let ePerm := MeasurableEquiv.piCongrLeft (fun _ : Option (Fin (n - 1)) => ℝ) ρ.symm
    have hPerm : MeasurePreserving ePerm
        (volume : Measure (Option (Fin (n - 1)) → ℝ)) volume :=
      ⟨ePerm.measurable, Measure.pi_map_piCongrLeft ρ.symm (fun _ => (volume : Measure ℝ))⟩
    have heOpt_some : ∀ (p : EJPState n × ℝ) (j : Fin (n - 1)), eOpt p (some j) = p.1 j :=
      fun p j => by
        simp [eOpt, MeasurableEquiv.piOptionEquivProd, MeasurableEquiv.piCongrLeft,
          Equiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
          MeasurableEquiv.piUnique, MeasurableEquiv.prodCongr, MeasurableEquiv.refl,
          Equiv.optionEquivSumPUnit]
    have heOpt_none : ∀ (p : EJPState n × ℝ), eOpt p none = p.2 := fun p => by
      simp [eOpt, MeasurableEquiv.piOptionEquivProd, MeasurableEquiv.piCongrLeft,
        Equiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
        MeasurableEquiv.piUnique, MeasurableEquiv.prodCongr, MeasurableEquiv.refl,
        Equiv.optionEquivSumPUnit]
    have heOpt_symm_fst : ∀ (f : Option (Fin (n - 1)) → ℝ) (j : Fin (n - 1)),
        (eOpt.symm f).1 j = f (some j) := fun f j => by
      simp [eOpt, MeasurableEquiv.piOptionEquivProd, MeasurableEquiv.piCongrLeft,
        Equiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
        MeasurableEquiv.piUnique, MeasurableEquiv.prodCongr, MeasurableEquiv.refl,
        Equiv.optionEquivSumPUnit]
    have heOpt_symm_snd : ∀ (f : Option (Fin (n - 1)) → ℝ), (eOpt.symm f).2 = f none := fun f => by
      simp [eOpt, MeasurableEquiv.piOptionEquivProd, MeasurableEquiv.piCongrLeft,
        Equiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
        MeasurableEquiv.piUnique, MeasurableEquiv.prodCongr, MeasurableEquiv.refl,
        Equiv.optionEquivSumPUnit]
    have hePerm_apply : ∀ (f : Option (Fin (n - 1)) → ℝ) (o : Option (Fin (n - 1))),
        ePerm f o = f (ρ o) := fun f o => by
      simp [ePerm, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    have hC_eq : mapC = eOpt.symm ∘ ePerm ∘ eOpt := by
      funext ⟨d, u⟩
      apply Prod.ext
      · funext j
        dsimp only [Function.comp_apply, mapC]
        rw [heOpt_symm_fst, hePerm_apply]
        dsimp only [ρ, Equiv.coe_fn_mk]
        split_ifs
        · exact (heOpt_none (d, u)).symm
        · exact (heOpt_some (d, u) _).symm
        · exact (heOpt_some (d, u) j).symm
      · dsimp only [Function.comp_apply, mapC]
        rw [heOpt_symm_snd, hePerm_apply]
        dsimp only [ρ, Equiv.coe_fn_mk]
        exact (heOpt_some (d, u) _).symm
    rw [hC_eq]
    exact heOpt.symm.comp (hPerm.comp heOpt)
  exact hC.comp (hB.comp hA)

/-! ### Main Lemma `lem:intensity` and Theorem `thm:ejp-stationary` -/

/-- Measurability of the event `{p | billiardActive p.1.1 i₀ p.2 = i}`. -/
theorem measurableSet_billiardActive_eq {n : ℕ} (i₀ i : Fin n) :
    MeasurableSet {p : EJPState n × ℝ | billiardActive p.1 i₀ p.2 = i} := by
  have hcum : ∀ k : Fin n, Measurable (fun d : EJPState n => cumGap d i₀ k) := fun k =>
    Finset.measurable_sum _ fun j _ => measurable_pi_apply j
  have hdec : {p : EJPState n × ℝ | billiardActive p.1 i₀ p.2 = i} =
      ⋃ (S : Finset (Fin n)),
        (⋂ k ∈ S, {p : EJPState n × ℝ | i₀.1 ≤ k.1 ∧ cumGap p.1 i₀ k ≤ p.2}) ∩
        (⋂ k ∈ (Finset.univ.filter (· ∉ S)), {p : EJPState n × ℝ |
          ¬ (i₀.1 ≤ k.1 ∧ cumGap p.1 i₀ k ≤ p.2)}) ∩
        {p : EJPState n × ℝ | (if h : S.Nonempty then S.max' h else i₀) = i} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨Finset.univ.filter fun k : Fin n => i₀.1 ≤ k.1 ∧ cumGap p.1 i₀ k ≤ p.2,
        ⟨fun k hk => (Finset.mem_filter.mp hk).2,
         fun k hk => fun h' => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h'⟩)⟩, h⟩
    · rintro ⟨S, ⟨h1, h2⟩, h3⟩
      have hSeq : (Finset.univ.filter fun k : Fin n => i₀.1 ≤ k.1 ∧ cumGap p.1 i₀ k ≤ p.2) = S := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hk => by by_contra hnot; exact h2 k hnot hk, fun hk => h1 k hk⟩
      unfold billiardActive
      rwa [hSeq]
  rw [hdec]
  refine MeasurableSet.iUnion fun S =>
    ((Finset.measurableSet_biInter S fun k _ =>
      (MeasurableSet.const _).inter
        (measurableSet_le ((hcum k).comp measurable_fst) measurable_snd)).inter
    (Finset.measurableSet_biInter (Finset.univ.filter (· ∉ S)) fun k _ =>
      ((MeasurableSet.const _).inter
        (measurableSet_le ((hcum k).comp measurable_fst) measurable_snd)).compl)).inter
    (MeasurableSet.const _)

/-- Measurability of `(d₀, s) ↦ ejpGapStep d₀ i₀ s`. -/
theorem measurable_ejpGapStep_fixed {n : ℕ} (i₀ : Fin n) :
    Measurable (fun p : EJPState n × ℝ => ejpGapStep p.1 i₀ p.2) := by
  have hpos_m : Measurable (fun d : EJPState n => ejpPositionsOfGaps d) :=
    measurable_pi_iff.mpr fun k => Finset.measurable_sum _ fun j _ => measurable_pi_apply j
  have hgaps_m : Measurable (fun t : Fin n → ℝ => ejpGapsOfPositions t) :=
    measurable_pi_iff.mpr fun j => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hupd_m : Measurable (fun p : EJPState n × ℝ =>
      Function.update (ejpPositionsOfGaps p.1) i₀ (ejpPositionsOfGaps p.1 i₀ + p.2)) := by
    refine measurable_pi_iff.mpr fun k => ?_
    by_cases hk : k = i₀
    · subst hk
      have hfun : (fun p : EJPState n × ℝ =>
          Function.update (ejpPositionsOfGaps p.1) k (ejpPositionsOfGaps p.1 k + p.2) k) =
          fun p => ejpPositionsOfGaps p.1 k + p.2 := by funext p; simp
      rw [hfun]
      exact ((measurable_pi_apply k).comp (hpos_m.comp measurable_fst)).add measurable_snd
    · have hfun : (fun p : EJPState n × ℝ =>
          Function.update (ejpPositionsOfGaps p.1) i₀ (ejpPositionsOfGaps p.1 i₀ + p.2) k) =
          fun p => ejpPositionsOfGaps p.1 k := by funext p; simp [hk]
      rw [hfun]
      exact (measurable_pi_apply k).comp (hpos_m.comp measurable_fst)
  exact hgaps_m.comp ((measurable_comp_sort n).comp hupd_m)

/-- Under `(☆)`, `0 < (σ ⟨0, hn⟩).toReal`. -/
theorem pmf_zero_pos_of_satisfiesStar {n : ℕ} {σ : PMF (Fin n)} (hσ : SatisfiesStar σ)
    (hn : 0 < n) : 0 < (σ ⟨0, hn⟩).toReal := by
  by_cases h1 : n = 1
  · subst h1
    have hsum : ∑ j : Fin 1, (σ j).toReal = 1 := by
      have htsum : ∑ j : Fin 1, σ j = 1 := by simpa [tsum_fintype] using σ.tsum_coe
      rw [← ENNReal.toReal_sum (fun j _ => PMF.apply_ne_top σ j), htsum, ENNReal.toReal_one]
    have : (σ ⟨0, Nat.zero_lt_one⟩).toReal = 1 := by simpa using hsum
    linarith
  · have h2 : 0 < n - 1 := by omega
    have hstar := (satisfiesStar_iff σ).mp hσ ⟨0, h2⟩
    have hcdf : cdf σ ⟨0, hn⟩ = (σ ⟨0, hn⟩).toReal := by
      rw [cdf_eq_sum]
      have hfilt : (Finset.univ.filter fun j : Fin n => j.1 ≤ 0) = {⟨0, hn⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_singleton]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdiv_pos : (0 : ℝ) < ((0 + 1 : ℕ) : ℝ) / (n : ℝ) := by positivity
    dsimp only at hstar
    rw [hcdf] at hstar
    linarith

/-! ### Cross-module equational lemmas -/

/-- Unfolding lemma for `ejpRate`. -/
theorem ejpRate_eq {n : ℕ} (σ : PMF (Fin n)) (i : Fin (n - 1)) :
    ejpRate σ i = (n : ℝ) * cdf σ ⟨i.1, by omega⟩ - ((i.1 + 1 : ℕ) : ℝ) := by rfl

/-- Unfolding lemma for `ejpStationaryMeasure`. -/
theorem ejpStationaryMeasure_eq {n : ℕ} (σ : PMF (Fin n)) :
    ejpStationaryMeasure σ = Measure.pi fun i : Fin (n - 1) => expMeasure (ejpRate σ i) := by rfl

/-- Unfolding lemma for `ejpDensity`. -/
theorem ejpDensity_eq {n : ℕ} (σ : PMF (Fin n)) (d : EJPState n) :
    ejpDensity σ d = ∏ i : Fin (n - 1), exponentialPDF (ejpRate σ i) (d i) := by rfl

/-- Measurability of `ejpDensity σ`. -/
theorem measurable_ejpDensity {n : ℕ} (σ : PMF (Fin n)) : Measurable (ejpDensity σ) := by
  exact Finset.measurable_prod _ fun j _ =>
    (measurable_exponentialPDFReal _).ennreal_ofReal.comp (measurable_pi_apply j)

/-- Unfolding lemma for `ejpPositionsOfGaps`. -/
theorem ejpPositionsOfGaps_eq {n : ℕ} (d : EJPState n) (k : Fin n) :
    ejpPositionsOfGaps d k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => j.1 < k.1), d j := by rfl

/-- Unfolding lemma for `ejpGapsOfPositions`. -/
theorem ejpGapsOfPositions_eq {n : ℕ} (t : Fin n → ℝ) (j : Fin (n - 1)) :
    ejpGapsOfPositions t j = t ⟨j.1 + 1, by omega⟩ - t ⟨j.1, by omega⟩ := by rfl

/-- Unfolding lemma for `ejpStepPositions`. -/
theorem ejpStepPositions_eq {n : ℕ} (t : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    ejpStepPositions t i x =
      (Function.update t i (t i + x)) ∘ Tuple.sort (Function.update t i (t i + x)) := by rfl

/-- Unfolding lemma for `ejpGapStep`. -/
theorem ejpGapStep_eq {n : ℕ} (d : EJPState n) (i : Fin n) (x : ℝ) :
    ejpGapStep d i x = ejpGapsOfPositions (ejpStepPositions (ejpPositionsOfGaps d) i x) := by rfl

/-- Unfolding lemma for `ejpStepMeasure`. -/
theorem ejpStepMeasure_eq {n : ℕ} (σ : PMF (Fin n)) (μ : Measure (EJPState n)) :
    ejpStepMeasure σ μ =
      (μ.prod (σ.toMeasure.prod (expMeasure 1))).map (fun z => ejpGapStep z.1 z.2.1 z.2.2) := by
  rfl

/-- Unfolding lemma for `cumGap`. -/
theorem cumGap_eq {n : ℕ} (d : EJPState n) (i₀ k : Fin n) :
    cumGap d i₀ k =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) => i₀.1 ≤ j.1 ∧ j.1 < k.1), d j := by rfl

/-- Coordinatewise unfolding lemma for `billiardState`. -/
theorem billiardState_apply {n : ℕ} (d : EJPState n) (i₀ : Fin n) (s : ℝ) (j : Fin (n - 1)) :
    billiardState d i₀ s j =
      let k := billiardActive d i₀ s
      let δ := s - cumGap d i₀ k
      if j.1 + 1 < i₀.1 then d j
      else if j.1 + 1 = i₀.1 then
        if hlt : i₀.1 < k.1 then d j + d ⟨i₀.1, by omega⟩ else d j + δ
      else if hjk : j.1 + 1 < k.1 then d ⟨j.1 + 1, by omega⟩
      else if j.1 + 1 = k.1 then δ
      else if j.1 = k.1 then d j - δ
      else d j := by rfl

/-- Evaluation of `ejpIntensityMeasure` on a measurable set. -/
theorem ejpIntensityMeasure_apply {n : ℕ} (σ : PMF (Fin n)) (i : Fin n)
    {A : Set (EJPState n)} (hA : MeasurableSet A) :
    ejpIntensityMeasure σ i A =
      ∫⁻ z, (∫⁻ s in Ico 0 z.2.2,
          Set.indicator
            {s : ℝ | billiardActive z.1 z.2.1 s = i ∧ ejpGapStep z.1 z.2.1 s ∈ A}
            (fun _ => (1 : ℝ≥0∞)) s ∂volume)
        ∂((ejpStationaryMeasure σ).prod (σ.toMeasure.prod (expMeasure 1))) := by
  exact Measure.ofMeasurable_apply A hA

/-- Unfolding lemma for `ejpRateCur`. -/
theorem ejpRateCur_eq {n : ℕ} (σ : PMF (Fin n)) (k : Fin n) :
    ejpRateCur σ k = if h : k.1 < n - 1 then ejpRate σ ⟨k.1, h⟩ else 0 := by rfl

/-- Unfolding lemma for `ejpRatePrev`. -/
theorem ejpRatePrev_eq {n : ℕ} (σ : PMF (Fin n)) (k : Fin n) :
    ejpRatePrev σ k = if h : 0 < k.1 then ejpRate σ ⟨k.1 - 1, by omega⟩ else 0 := by rfl

/-- First-coordinate unfolding lemma for `invMapLt`. -/
theorem invMapLt_fst_apply {n : ℕ} (i₀ i : Fin n) (h : i₀.1 < i.1) (p : EJPState n × ℝ)
    (j : Fin (n - 1)) :
    (invMapLt i₀ i h p).1 j =
      if j.1 + 1 = i₀.1 then p.1 j - p.2
      else if j.1 = i₀.1 then p.2
      else if h1 : i₀.1 < j.1 ∧ j.1 < i.1 then p.1 ⟨j.1 - 1, by omega⟩
      else if j.1 = i.1 then p.1 j + p.1 ⟨i.1 - 1, by omega⟩
      else p.1 j := by rfl

/-- Second-coordinate unfolding lemma for `invMapLt`. -/
theorem invMapLt_snd {n : ℕ} (i₀ i : Fin n) (h : i₀.1 < i.1) (p : EJPState n × ℝ) :
    (invMapLt i₀ i h p).2 = p.1 ⟨i.1 - 1, by omega⟩ := by rfl

/-- First-coordinate unfolding lemma for `fwdMapLt`. -/
theorem fwdMapLt_fst_apply {n : ℕ} (i₀ i : Fin n) (h : i₀.1 < i.1) (q : EJPState n × ℝ)
    (j : Fin (n - 1)) :
    (fwdMapLt i₀ i h q).1 j =
      if j.1 + 1 = i₀.1 then q.1 j + q.1 ⟨i₀.1, by omega⟩
      else if h1 : i₀.1 ≤ j.1 ∧ j.1 + 1 < i.1 then q.1 ⟨j.1 + 1, by omega⟩
      else if j.1 + 1 = i.1 then q.2
      else if j.1 = i.1 then q.1 j - q.2
      else q.1 j := by rfl

end Papers.arxiv_2410_08714

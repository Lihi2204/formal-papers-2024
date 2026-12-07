module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimal Communication-Cost Statistical Learning", arXiv:2406.08193 (v1),
   https://arxiv.org/abs/2406.08193v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08193.ExpectedLogRank

import Mathlib.Analysis.Convex.Integral
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Unordered Exponential Race Reduction for Ordered Random Coding

This module reduces the expected ORC log-rank $\mathbb{E}[\log(K + 1)]$ to an unordered
exponential race over i.i.d. codewords and standard exponential variables, and establishes the
conditional Jensen upper bound (`integral_log_orcIndexLaw_le_expSurvive`) over the remaining
$m$ candidates (`Theis & Yosri 2022`, Theorem 3.2; `main.tex`, Section V Part iii, line 328).

## Main declarations

* `Papers.arxiv_2406_08193.expSurvive`
* `Papers.arxiv_2406_08193.integral_log_orcIndexLaw_le_expSurvive`

## Source correspondence

* `main.tex`, Section V Part iii (line 328).
-/

public section

noncomputable section

namespace Papers.arxiv_2406_08193

open MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Papers.arxiv_2406_08193

section ExpectedLogRankRace

variable {W : Type*} [MeasurableSpace W]

private lemma measurePreserving_sort_codebook {M : ℕ} (Q : Measure W) [IsProbabilityMeasure Q] :
    MeasurePreserving (fun p : (Fin M → W) × (Fin M → ℝ) ↦ (p.1 ∘ Tuple.sort p.2, p.2))
      ((codebookMeasure Q M).prod (Measure.pi fun _ : Fin M ↦ expMeasure 1))
      ((codebookMeasure Q M).prod (Measure.pi fun _ : Fin M ↦ expMeasure 1)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let Φ : (Fin M → W) × (Fin M → ℝ) → (Fin M → W) × (Fin M → ℝ) :=
    fun p ↦ (p.1 ∘ Tuple.sort p.2, p.2)
  have hcoord : ∀ i : Fin M, Measurable (fun p : (Fin M → W) × (Fin M → ℝ) ↦
      p.1 (Tuple.sort p.2 i)) := fun i s hs ↦ by
    have hpre : (fun p : (Fin M → W) × (Fin M → ℝ) ↦ p.1 (Tuple.sort p.2 i)) ⁻¹' s =
        ⋃ σ : Equiv.Perm (Fin M),
          (univ ×ˢ {e : Fin M → ℝ | Tuple.sort e = σ}) ∩
            {p : (Fin M → W) × (Fin M → ℝ) | p.1 (σ i) ∈ s} := by
      ext p
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_prod, mem_univ, true_and,
        mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨Tuple.sort p.2, rfl, h⟩, fun ⟨_, hσ, h⟩ ↦ hσ.symm ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun σ ↦
      (MeasurableSet.univ.prod (measurableSet_sort_eq σ)).inter
        (((measurable_pi_apply (σ i)).comp measurable_fst) hs)
  have hmeas : Measurable Φ := (measurable_pi_iff.mpr hcoord).prodMk measurable_snd
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.prod_apply_symm (hmeas hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun e ↦ ?_
  set σ := Tuple.sort e
  have hpre_c : (fun c : Fin M → W ↦ (c, e)) ⁻¹' (Φ ⁻¹' s) =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin M ↦ W) σ.symm) ⁻¹'
        ((fun c : Fin M → W ↦ (c, e)) ⁻¹' s) := by
    ext c
    simp only [mem_preimage, Φ]
    have hpi : MeasurableEquiv.piCongrLeft (fun _ : Fin M ↦ W) σ.symm c = c ∘ σ := by
      ext i
      change Equiv.piCongrLeft (fun _ : Fin M ↦ W) σ.symm c i = c (σ i)
      simpa using Equiv.piCongrLeft_apply_apply (fun _ : Fin M ↦ W) σ.symm c (σ i)
    rw [hpi]
  have hpres := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin M ↦ Q) σ.symm
  have hs_c : MeasurableSet ((fun c : Fin M → W ↦ (c, e)) ⁻¹' s) := measurable_prodMk_right hs
  rw [hpre_c, codebookMeasure_def, hpres.measure_preimage hs_c.nullMeasurableSet]

private def raceWinner (M : ℕ) [NeZero M] (P : Kernel W W) (Q : Measure W) (w : W)
    (c : Fin M → W) (e : Fin M → ℝ) : Fin M :=
  firstArgmax (fun i : Fin M ↦ orcScore P Q w (c i) (-Real.log (e i)))

private lemma measurable_raceWinner (M : ℕ) [NeZero M] (P : Kernel W W) (Q : Measure W) (w : W) :
    Measurable (fun p : (Fin M → W) × (Fin M → ℝ) ↦ raceWinner M P Q w p.1 p.2) :=
  measurable_firstArgmax (measurableSet_orcScore_le P Q w
    (fun i ↦ (measurable_pi_apply i).comp measurable_fst)
    (fun i ↦ (Real.measurable_log.comp ((measurable_pi_apply i).comp measurable_snd)).neg))

private def raceRank (M : ℕ) [NeZero M] (P : Kernel W W) (Q : Measure W) (w : W)
    (c : Fin M → W) (e : Fin M → ℝ) : ℕ :=
  (Finset.univ.filter fun j : Fin M ↦ e j < e (raceWinner M P Q w c e)).card

private lemma measurable_raceRank (M : ℕ) [NeZero M] (P : Kernel W W) (Q : Measure W) (w : W) :
    Measurable (fun p : (Fin M → W) × (Fin M → ℝ) ↦ raceRank M P Q w p.1 p.2) := by
  have heq : (fun p : (Fin M → W) × (Fin M → ℝ) ↦ raceRank M P Q w p.1 p.2) =
      fun p ↦ ∑ j : Fin M, if p.2 j < p.2 (raceWinner M P Q w p.1 p.2) then 1 else 0 := by
    ext p; rw [raceRank, Finset.card_filter]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hw_meas : Measurable (fun p : (Fin M → W) × (Fin M → ℝ) ↦
      p.2 (raceWinner M P Q w p.1 p.2)) := by
    intro s hs
    have hpre : (fun p : (Fin M → W) × (Fin M → ℝ) ↦ p.2 (raceWinner M P Q w p.1 p.2)) ⁻¹' s =
        ⋃ k : Fin M, ({p | raceWinner M P Q w p.1 p.2 = k} ∩ {p | p.2 k ∈ s}) := by
      ext p; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨raceWinner M P Q w p.1 p.2, rfl, h⟩, fun ⟨_, hk, h⟩ ↦ hk ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦
      ((measurable_raceWinner M P Q w) (measurableSet_singleton k)).inter
        (((measurable_pi_apply k).comp measurable_snd) hs)
  have hlt : MeasurableSet {p : (Fin M → W) × (Fin M → ℝ) |
      p.2 j < p.2 (raceWinner M P Q w p.1 p.2)} :=
    measurableSet_lt ((measurable_pi_apply j).comp measurable_snd) hw_meas
  exact Measurable.ite hlt measurable_const measurable_const

private def raceNonzero (M : ℕ) (P : Kernel W W) (Q : Measure W) (w : W) : Set (Fin M → W) :=
  {c | ∃ i : Fin M, rnDensity P Q w (c i) ≠ 0}

private lemma measurableSet_raceNonzero (M : ℕ) (P : Kernel W W) (Q : Measure W) (w : W) :
    MeasurableSet (raceNonzero M P Q w) := by
  have heq : raceNonzero M P Q w = ⋃ i : Fin M, {c : Fin M → W | rnDensity P Q w (c i) ≠ 0} := by
    ext c; simp [raceNonzero]
  rw [heq]
  exact MeasurableSet.iUnion fun i ↦
    (((measurable_rnDensity P Q w).comp (measurable_pi_apply i)) (measurableSet_singleton 0)).compl

private def raceGood (M : ℕ) (P : Kernel W W) (Q : Measure W) (w : W) :
    Set ((Fin M → W) × (Fin M → ℝ)) :=
  (raceNonzero M P Q w ×ˢ univ) ∩ {p | (∀ i : Fin M, 0 < p.2 i) ∧ Function.Injective p.2 ∧
    ∀ i j : Fin M, i ≠ j → rnDensity P Q w (p.1 i) ≠ 0 → rnDensity P Q w (p.1 j) ≠ 0 →
      p.2 i / rnDensity P Q w (p.1 i) ≠ p.2 j / rnDensity P Q w (p.1 j)}

private lemma measurableSet_raceGood (M : ℕ) (P : Kernel W W) (Q : Measure W) (w : W) :
    MeasurableSet (raceGood M P Q w) := by
  have heq : raceGood M P Q w = (raceNonzero M P Q w ×ˢ univ) ∩
      ((⋂ i : Fin M, {p : (Fin M → W) × (Fin M → ℝ) | 0 < p.2 i}) ∩
        (⋂ i : Fin M, ⋂ j : Fin M, ⋂ (_ : i ≠ j),
          ({p : (Fin M → W) × (Fin M → ℝ) | p.2 i = p.2 j}ᶜ ∩
            ({p | rnDensity P Q w (p.1 i) = 0} ∪ {p | rnDensity P Q w (p.1 j) = 0} ∪
              {p | p.2 i / rnDensity P Q w (p.1 i) =
                p.2 j / rnDensity P Q w (p.1 j)}ᶜ)))) := by
    ext ⟨c, e⟩
    simp only [raceGood, mem_inter_iff, mem_prod, mem_univ, and_true, mem_iInter, mem_compl_iff,
      mem_union, mem_ofPred_eq, Function.Injective]
    refine and_congr_right' ⟨fun ⟨hpos, hinj, hdist⟩ ↦ ⟨hpos, fun i j hij ↦
      ⟨fun heq ↦ hij (hinj heq), by
        by_cases hi : rnDensity P Q w (c i) = 0
        · exact Or.inl (Or.inl hi)
        · by_cases hj : rnDensity P Q w (c j) = 0
          · exact Or.inl (Or.inr hj)
          · exact Or.inr (hdist i j hij hi hj)⟩⟩,
      fun ⟨hpos, hrest⟩ ↦ ⟨hpos, fun i j hij ↦ by
        by_contra hne
        exact (hrest i j hne).1 hij, fun i j hij hi hj ↦ by
        rcases (hrest i j hij).2 with (h | h) | h
        · exact absurd h hi
        · exact absurd h hj
        · exact h⟩⟩
  rw [heq]
  have hρ : ∀ i : Fin M, Measurable (fun p : (Fin M → W) × (Fin M → ℝ) ↦
      rnDensity P Q w (p.1 i)) := fun i ↦
    (measurable_rnDensity P Q w).comp ((measurable_pi_apply i).comp measurable_fst)
  have he : ∀ i : Fin M, Measurable (fun p : (Fin M → W) × (Fin M → ℝ) ↦ p.2 i) := fun i ↦
    (measurable_pi_apply i).comp measurable_snd
  refine ((measurableSet_raceNonzero M P Q w).prod MeasurableSet.univ).inter
    ((MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (he i)).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        ((measurableSet_eq_fun (he i) (he j)).compl).inter
          ((((hρ i) (measurableSet_singleton 0)).union
            ((hρ j) (measurableSet_singleton 0))).union
            ((measurableSet_eq_fun ((he i).div (hρ i)) ((he j).div (hρ j))).compl))))

private lemma ae_raceGood_on_raceNonzero (M : ℕ) (P : Kernel W W) (Q : Measure W) (w : W) :
    ∀ᵐ p ∂((codebookMeasure Q M).prod (Measure.pi fun _ : Fin M ↦ expMeasure 1)),
      p ∈ raceNonzero M P Q w ×ˢ univ → p ∈ raceGood M P Q w := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  set E := Measure.pi fun _ : Fin M ↦ expMeasure 1
  set Bad := (raceNonzero M P Q w ×ˢ univ) \ raceGood M P Q w
  have hBad_meas : MeasurableSet Bad :=
    ((measurableSet_raceNonzero M P Q w).prod MeasurableSet.univ).diff
      (measurableSet_raceGood M P Q w)
  suffices h0 : ((codebookMeasure Q M).prod E) Bad = 0 by
    have h_eq : {p : (Fin M → W) × (Fin M → ℝ) |
        ¬ (p ∈ raceNonzero M P Q w ×ˢ univ → p ∈ raceGood M P Q w)} = Bad := by
      ext p; simp [Bad]
    exact ae_iff.mpr (h_eq ▸ h0)
  rw [Measure.prod_apply hBad_meas]
  refine lintegral_eq_zero_iff' (measurable_measure_prodMk_left hBad_meas).aemeasurable |>.mpr
    (ae_of_all _ fun c ↦ ?_)
  have hsub : (fun e : Fin M → ℝ ↦ (c, e)) ⁻¹' Bad ⊆
      {e : Fin M → ℝ | ¬ ((∀ i, 0 < e i) ∧ Function.Injective e ∧
        ∀ i j, i ≠ j → rnDensity P Q w (c i) ≠ 0 → rnDensity P Q w (c j) ≠ 0 →
          e i / rnDensity P Q w (c i) ≠ e j / rnDensity P Q w (c j))} := by
    intro e ⟨hmem, hnot⟩ hok
    exact hnot ⟨hmem, hok⟩
  have h_ae : ∀ᵐ e ∂E, (∀ i, 0 < e i) ∧ Function.Injective e ∧
      ∀ i j, i ≠ j → rnDensity P Q w (c i) ≠ 0 → rnDensity P Q w (c j) ≠ 0 →
        e i / rnDensity P Q w (c i) ≠ e j / rnDensity P Q w (c j) := by
    have h1 := ae_expRace_distinct_and_pos (fun i ↦ rnDensity P Q w (c i))
    have h2 := ae_expRace_distinct_and_pos (fun _ : Fin M ↦ (1 : ℝ))
    filter_upwards [h1, h2] with e ⟨hp, hd⟩ ⟨_, hi⟩
    exact ⟨hp, fun i j heq ↦ by
      by_contra hne
      exact absurd heq (by simpa using hi i j hne one_ne_zero one_ne_zero), hd⟩
  exact measure_mono_null hsub (ae_iff.mp h_ae)

private def sortedOrcEncoder (M : ℕ) [NeZero M] (P : Kernel W W) (Q : Measure W) (w : W)
    (p : (Fin M → W) × (Fin M → ℝ)) : Fin M :=
  orcEncoder P Q w (p.1 ∘ Tuple.sort p.2) (fun k ↦ -Real.log (p.2 (Tuple.sort p.2 k)))

private lemma measurable_sortedOrcEncoder (M : ℕ) [NeZero M] (P : Kernel W W) (Q : Measure W)
    (w : W) : Measurable (sortedOrcEncoder M P Q w) := by
  have hm_sort : Measurable (fun p : (Fin M → W) × (Fin M → ℝ) ↦
      p.1 ∘ Tuple.sort p.2) := by
    refine measurable_pi_iff.mpr fun i s hs ↦ ?_
    have hpre : (fun p : (Fin M → W) × (Fin M → ℝ) ↦ p.1 (Tuple.sort p.2 i)) ⁻¹' s =
        ⋃ σ : Equiv.Perm (Fin M),
          (univ ×ˢ {e : Fin M → ℝ | Tuple.sort e = σ}) ∩
            {p : (Fin M → W) × (Fin M → ℝ) | p.1 (σ i) ∈ s} := by
      ext p
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_prod, mem_univ, true_and,
        mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨Tuple.sort p.2, rfl, h⟩, fun ⟨_, hσ, h⟩ ↦ hσ.symm ▸ h⟩
    change MeasurableSet ((fun p : (Fin M → W) × (Fin M → ℝ) ↦ p.1 (Tuple.sort p.2 i)) ⁻¹' s)
    rw [hpre]
    exact MeasurableSet.iUnion fun σ ↦
      (MeasurableSet.univ.prod (measurableSet_sort_eq σ)).inter
        (((measurable_pi_apply (σ i)).comp measurable_fst) hs)
  have hsorted_eq : sortedOrcEncoder M P Q w = fun p : (Fin M → W) × (Fin M → ℝ) ↦
      firstArgmax (fun i ↦ orcScore P Q w (p.1 (Tuple.sort p.2 i))
        (orderedGumbel (fun k ↦ -Real.log (p.2 (Tuple.sort p.2 k))) i)) := by
    ext p; simp [sortedOrcEncoder, orcEncoder_def]
  rw [hsorted_eq]
  exact measurable_firstArgmax (measurableSet_orcScore_le P Q w
    (fun i ↦ (measurable_pi_apply i).comp hm_sort)
    (fun i ↦ (measurable_orderedGumbel_apply i).comp (measurable_pi_iff.mpr fun k ↦
      (Real.measurable_log.comp ((measurable_pi_apply k).comp
        ((measurable_comp_sort M).comp measurable_snd))).neg)))

private lemma orcIndexLaw_eq_map_sortedOrcEncoder {M : ℕ} [NeZero M] (P : Kernel W W)
    (Q : Measure W) [IsProbabilityMeasure Q] (w : W) :
    orcIndexLaw (N := M) P Q w =
      ((codebookMeasure Q M).prod (Measure.pi fun _ : Fin M ↦ expMeasure 1)).map
        (sortedOrcEncoder M P Q w) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  set E := Measure.pi fun _ : Fin M ↦ expMeasure 1
  set μ := (codebookMeasure Q M).prod E
  have h1 : orcIndexLaw (N := M) P Q w =
      μ.map (fun p : (Fin M → W) × (Fin M → ℝ) ↦
        orcEncoder P Q w p.1 (fun k ↦ -Real.log (p.2 (Tuple.sort p.2 k)))) := by
    rw [orcIndexLaw_eq_map_renyi]
    have hm1 : Measurable (fun p : (Fin M → W) × (Fin M → ℝ) ↦
        orcEncoder P Q w p.1 (fun k ↦ -Real.log (p.2 k))) := by
      simp_rw [orcEncoder_def]
      exact measurable_firstArgmax (measurableSet_orcScore_le P Q w
        (fun i ↦ (measurable_pi_apply i).comp measurable_fst)
        (fun i ↦ (measurable_orderedGumbel_apply i).comp ((measurable_pi_iff.mpr fun k ↦
          (Real.measurable_log.comp ((measurable_pi_apply k).comp measurable_snd)).neg))))
    have hren_eq : ((codebookMeasure Q M).prod E).map
          (Prod.map id (renyiOrder M)) =
        ((codebookMeasure Q M).prod E).map
          (Prod.map id (fun e : Fin M → ℝ ↦ e ∘ Tuple.sort e)) := by
      rw [← Measure.map_prod_map _ _ measurable_id (measurable_renyiOrder M),
        ← Measure.map_prod_map _ _ measurable_id (measurable_comp_sort M),
        Measure.map_id, map_renyiOrder_eq_map_sort M]
    have hr1 : (fun p : (Fin M → W) × (Fin M → ℝ) ↦
          orcEncoder P Q w p.1 (fun k ↦ -Real.log (renyiOrder M p.2 k))) =
        (fun p : (Fin M → W) × (Fin M → ℝ) ↦
          orcEncoder P Q w p.1 (fun k ↦ -Real.log (p.2 k))) ∘ Prod.map id (renyiOrder M) := rfl
    have hr2 : (fun p : (Fin M → W) × (Fin M → ℝ) ↦
          orcEncoder P Q w p.1 (fun k ↦ -Real.log (p.2 (Tuple.sort p.2 k)))) =
        (fun p : (Fin M → W) × (Fin M → ℝ) ↦
          orcEncoder P Q w p.1 (fun k ↦ -Real.log (p.2 k))) ∘
            Prod.map id (fun e : Fin M → ℝ ↦ e ∘ Tuple.sort e) := rfl
    rw [hr1, hr2, ← Measure.map_map hm1 (measurable_id.prodMap (measurable_renyiOrder M)),
      ← Measure.map_map hm1 (measurable_id.prodMap (measurable_comp_sort M)), hren_eq]
  rw [h1]
  have hm2 : Measurable (fun p : (Fin M → W) × (Fin M → ℝ) ↦
      orcEncoder P Q w p.1 (fun k ↦ -Real.log (p.2 (Tuple.sort p.2 k)))) := by
    simp_rw [orcEncoder_def]
    exact measurable_firstArgmax (measurableSet_orcScore_le P Q w
      (fun i ↦ (measurable_pi_apply i).comp measurable_fst)
      (fun i ↦ (measurable_orderedGumbel_apply i).comp (measurable_pi_iff.mpr fun k ↦
        (Real.measurable_log.comp ((measurable_pi_apply k).comp
          ((measurable_comp_sort M).comp measurable_snd))).neg)))
  have hcomp : sortedOrcEncoder M P Q w =
      (fun p : (Fin M → W) × (Fin M → ℝ) ↦
        orcEncoder P Q w p.1 (fun k ↦ -Real.log (p.2 (Tuple.sort p.2 k)))) ∘
          (fun p ↦ (p.1 ∘ Tuple.sort p.2, p.2)) := rfl
  rw [hcomp, ← Measure.map_map hm2 (measurePreserving_sort_codebook Q).measurable,
    (measurePreserving_sort_codebook Q).map_eq]

private lemma integral_log_orcIndexLaw_le_raceRank {M : ℕ} [NeZero M] (P : Kernel W W)
    (Q : Measure W) [IsProbabilityMeasure Q] (w : W) :
    ∫ k : Fin M, Real.log ((k : ℝ) + 1) ∂(orcIndexLaw P Q w) ≤
      ∫ p in raceGood M P Q w,
        Real.log ((raceRank M P Q w p.1 p.2 : ℝ) + 1)
          ∂((codebookMeasure Q M).prod (Measure.pi fun _ : Fin M ↦ expMeasure 1)) +
      (Q.real {x | rnDensity P Q w x = 0}) ^ M * Real.log (M : ℝ) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  set E := Measure.pi fun _ : Fin M ↦ expMeasure 1
  set μ := (codebookMeasure Q M).prod E
  let logM : Fin M → ℝ := fun k ↦ Real.log ((k : ℝ) + 1)
  have hlogM : Measurable logM := measurable_from_top
  have hm_fn := measurable_sortedOrcEncoder M P Q w
  rw [orcIndexLaw_eq_map_sortedOrcEncoder,
    integral_map hm_fn.aemeasurable hlogM.aestronglyMeasurable]
  have hf_int : Integrable (fun p : (Fin M → W) × (Fin M → ℝ) ↦
      Real.log ((sortedOrcEncoder M P Q w p : ℕ) + 1)) μ :=
    Integrable.of_mem_Icc 0 (Real.log (M : ℝ)) (hlogM.comp hm_fn).aemeasurable
      (ae_of_all _ fun p ↦ by
        have hlt : ((sortedOrcEncoder M P Q w p : ℕ) : ℝ) + 1 ≤ M := by
          exact_mod_cast (sortedOrcEncoder M P Q w p).isLt
        have h0 : (0 : ℝ) ≤ (sortedOrcEncoder M P Q w p : ℕ) := Nat.cast_nonneg _
        exact Set.mem_Icc.mpr ⟨Real.log_nonneg (by linarith),
          Real.log_le_log (by linarith) hlt⟩)
  have hS_meas : MeasurableSet (raceNonzero M P Q w ×ˢ (univ : Set (Fin M → ℝ))) :=
    (measurableSet_raceNonzero M P Q w).prod MeasurableSet.univ
  rw [← integral_add_compl hS_meas hf_int]
  have hhead : ∫ p in raceNonzero M P Q w ×ˢ univ,
        Real.log ((sortedOrcEncoder M P Q w p : ℕ) + 1) ∂μ =
      ∫ p in raceGood M P Q w,
        Real.log ((raceRank M P Q w p.1 p.2 : ℝ) + 1) ∂μ := by
    have hsub_ae : (raceNonzero M P Q w ×ˢ (univ : Set (Fin M → ℝ))) =ᵐ[μ] raceGood M P Q w := by
      have hae1 := ae_raceGood_on_raceNonzero M P Q w
      refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
      · have hsub : (raceNonzero M P Q w ×ˢ (univ : Set (Fin M → ℝ))) \ raceGood M P Q w ⊆
            {p | ¬ (p ∈ raceNonzero M P Q w ×ˢ univ → p ∈ raceGood M P Q w)} := fun p ⟨h1, h2⟩ h ↦
          h2 (h h1)
        exact measure_mono_null hsub (ae_iff.mp hae1)
      · have hemp : raceGood M P Q w \ (raceNonzero M P Q w ×ˢ (univ : Set (Fin M → ℝ))) = ∅ :=
          Set.sdiff_eq_empty.mpr fun p hp ↦ hp.1
        rw [hemp, measure_empty]
    rw [Measure.restrict_congr_set hsub_ae]
    refine setIntegral_congr_ae (measurableSet_raceGood M P Q w) ?_
    filter_upwards with ⟨c, e⟩ hmem
    rcases hmem with ⟨⟨⟨i_nz, hi_nz⟩, _⟩, he_pos, he_inj, he_dist⟩
    set σ := Tuple.sort e
    have he_mono : StrictMono (e ∘ σ) := fun a b hab ↦
      (Tuple.monotone_sort e hab.le).lt_of_ne fun heq ↦ hab.ne (σ.injective (he_inj heq))
    have hanti : Antitone (fun k ↦ -Real.log (e (σ k))) := fun a b hab ↦
      neg_le_neg (Real.log_le_log (he_pos (σ a)) (he_mono.monotone hab))
    have hord : orderedGumbel (fun k ↦ -Real.log (e (σ k))) =
        fun k ↦ -Real.log (e (σ k)) := by
      ext k; simp only [orderedGumbel_def, Function.comp_apply]
      rw [show Tuple.sortDesc (fun k ↦ -Real.log (e (σ k))) = 1 from
        (Tuple.eq_sortDesc_iff.mpr ⟨hanti,
          (Tuple.isStable_iff _ 1).mpr fun _ _ _ ↦ Iff.rfl⟩).symm]; rfl
    set i₀ := raceWinner M P Q w c e
    have hi₀_nz : rnDensity P Q w (c i₀) ≠ 0 := by
      intro hi0
      have hle := apply_le_firstArgmax
        (fun i ↦ orcScore P Q w (c i) (-Real.log (e i))) i_nz
      change orcScore P Q w (c i_nz) (-Real.log (e i_nz)) ≤
        orcScore P Q w (c i₀) (-Real.log (e i₀)) at hle
      simp only [orcScore_def, hi0, hi_nz, ↓reduceIte] at hle
      exact not_le_of_gt (WithBot.bot_lt_coe _) hle
    have horc_eq : orcEncoder P Q w (c ∘ σ) (fun k ↦ -Real.log (e (σ k))) = σ.symm i₀ := by
      rw [orcEncoder_def, hord]
      refine firstArgmax_eq_iff.mpr ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
      · simp only [Function.comp_apply, Equiv.apply_symm_apply]
        exact apply_le_firstArgmax
          (fun i ↦ orcScore P Q w (c i) (-Real.log (e i))) (σ k)
      · have hne : σ k ≠ i₀ := fun h ↦ hk.ne (by rw [← h, Equiv.symm_apply_apply])
        simp only [Function.comp_apply, Equiv.apply_symm_apply]
        by_cases hk0 : rnDensity P Q w (c (σ k)) = 0
        · simp [orcScore_def, hk0, hi₀_nz, WithBot.bot_lt_coe]
        · have hle : orcScore P Q w (c (σ k)) (-Real.log (e (σ k))) ≤
              orcScore P Q w (c i₀) (-Real.log (e i₀)) := by
            have h := apply_le_firstArgmax
              (fun i ↦ orcScore P Q w (c i) (-Real.log (e i))) (σ k)
            exact h
          refine lt_of_le_of_ne hle fun heq ↦ ?_
          have heq' := heq
          simp only [orcScore_def] at heq'
          have h1 := orcScore_neg_log_le_iff (rnDensity_nonneg P Q w (c (σ k)))
            (rnDensity_nonneg P Q w (c i₀)) (he_pos (σ k)) (he_pos i₀) |>.mp heq'.le
          have h2 := orcScore_neg_log_le_iff (rnDensity_nonneg P Q w (c i₀))
            (rnDensity_nonneg P Q w (c (σ k))) (he_pos i₀) (he_pos (σ k)) |>.mp heq'.symm.le
          simp only [expTimeScore_def, hk0, hi₀_nz, ↓reduceIte, WithTop.coe_le_coe] at h1 h2
          exact he_dist (σ k) i₀ hne hk0 hi₀_nz (le_antisymm h2 h1)
    have hcard : (σ.symm i₀ : ℕ) = raceRank M P Q w c e := by
      rw [raceRank]
      have hfin : (Finset.univ.filter fun j : Fin M ↦ e j < e i₀).card =
          (Finset.univ.filter fun k : Fin M ↦ k < σ.symm i₀).card := by
        refine Finset.card_bij (fun j _ ↦ σ.symm j) (fun j hj ↦ ?_)
          (fun j₁ _ j₂ _ h ↦ σ.symm.injective h)
          (fun k hk ↦ ⟨σ k, ?_, Equiv.symm_apply_apply _ _⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_contra hnot
          rcases le_or_gt (σ.symm i₀) (σ.symm j) with hle | hlt
          · have : e i₀ ≤ e j := by
              simpa [Function.comp_apply] using he_mono.monotone hle
            linarith
          · exact hnot hlt
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
          simpa [Function.comp_apply] using he_mono hk
      have hIio : (Finset.univ.filter fun k : Fin M ↦ k < σ.symm i₀) =
          Finset.Iio (σ.symm i₀) := by ext; simp
      rw [hfin, hIio, Fin.card_Iio]
    dsimp only [sortedOrcEncoder]
    rw [horc_eq, hcard]
  have htail : ∫ p in (raceNonzero M P Q w ×ˢ univ)ᶜ,
        Real.log ((sortedOrcEncoder M P Q w p : ℕ) + 1) ∂μ ≤
      (Q.real {x | rnDensity P Q w x = 0}) ^ M * Real.log (M : ℝ) := by
    have hcomp_set : (raceNonzero M P Q w ×ˢ (univ : Set (Fin M → ℝ)))ᶜ =
        (raceNonzero M P Q w)ᶜ ×ˢ univ := by ext ⟨c, e⟩; simp
    rw [hcomp_set]
    have hle_const : ∀ p : (Fin M → W) × (Fin M → ℝ),
        Real.log ((sortedOrcEncoder M P Q w p : ℕ) + 1) ≤ Real.log (M : ℝ) := fun p ↦
      Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) (sortedOrcEncoder M P Q w p : ℕ)])
        (by exact_mod_cast (sortedOrcEncoder M P Q w p).isLt)
    have hmono := setIntegral_mono_on (hf_int.integrableOn)
      ((integrable_const (Real.log (M : ℝ))).integrableOn)
      ((measurableSet_raceNonzero M P Q w).compl.prod MeasurableSet.univ)
      (fun p _ ↦ hle_const p)
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Measure.prod_prod,
      measure_univ, mul_one] at hmono
    have hc_compl : (raceNonzero M P Q w)ᶜ = Set.pi Set.univ (fun _ : Fin M ↦
        {x : W | rnDensity P Q w x = 0}) := by
      ext c; simp [raceNonzero]
    have hcomp_meas : ((codebookMeasure Q M) (raceNonzero M P Q w)ᶜ).toReal =
        (Q.real {x | rnDensity P Q w x = 0}) ^ M := by
      rw [codebookMeasure_def, hc_compl, Measure.pi_pi, Finset.prod_const, Finset.card_fin,
        ENNReal.toReal_pow]; rfl
    rw [hcomp_meas] at hmono
    exact hmono
  linarith [hhead, htail]

private lemma measure_pi_smul_restrict {m : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {A : Set α} (hA : MeasurableSet A) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    (Measure.pi fun _ : Fin m ↦ c • μ.restrict A) =
      (c ^ m) • (Measure.pi fun _ : Fin m ↦ μ).restrict {p : Fin m → α | ∀ j, p j ∈ A} := by
  have : ∀ j : Fin m, IsFiniteMeasure (c • μ.restrict A) := fun _ ↦
    ⟨by
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) (measure_lt_top _ _)⟩
  refine Measure.pi_eq fun s hs ↦ ?_
  have hS_meas : MeasurableSet {p : Fin m → α | ∀ j, p j ∈ A} := by
    rw [show {p : Fin m → α | ∀ j, p j ∈ A} = Set.pi Set.univ (fun _ ↦ A) by ext p; simp]
    exact MeasurableSet.univ_pi fun _ ↦ hA
  have hinter : Set.univ.pi s ∩ {p : Fin m → α | ∀ j, p j ∈ A} =
      Set.univ.pi (fun j ↦ s j ∩ A) := by
    ext p
    simp only [mem_inter_iff, mem_pi, mem_univ, forall_true_left, mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ j ↦ ⟨h1 j, h2 j⟩, fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩⟩
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hs),
    hinter, Measure.pi_pi]
  simp only [smul_apply, smul_eq_mul, Measure.restrict_apply (hs _)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

private lemma expSurvive_meas_and_pos (P : Kernel W W) (Q : Measure W) [IsProbabilityMeasure Q]
    (w : W) (t : ℝ) :
    MeasurableSet {p : W × ℝ | t * rnDensity P Q w p.1 < p.2 ∧ 0 < p.2} ∧
      0 < (Q.prod (expMeasure 1)).real
        {p : W × ℝ | t * rnDensity P Q w p.1 < p.2 ∧ 0 < p.2} := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let A : Set (W × ℝ) := {p | t * rnDensity P Q w p.1 < p.2 ∧ 0 < p.2}
  have hA : MeasurableSet A :=
    (measurableSet_lt (measurable_const.mul ((measurable_rnDensity P Q w).comp measurable_fst))
      measurable_snd).inter (measurableSet_lt measurable_const measurable_snd)
  refine ⟨hA, ?_⟩
  rw [measureReal_def, Measure.prod_apply hA]
  have hpos_integrand : ∀ c : W, (0 : ℝ≥0∞) <
      (expMeasure 1) ((fun x ↦ (c, x)) ⁻¹' A) := fun c ↦ by
    let b := max (t * rnDensity P Q w c) 0
    have hpre : (fun x : ℝ ↦ (c, x)) ⁻¹' A = Ioi b := by
      ext x; simp [A, b, max_lt_iff]
    rw [hpre, TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one b]
    have hb : 0 ≤ b := le_max_right _ _
    simp only [one_mul, ite_eq_left_iff.mpr fun h ↦ absurd hb h, ENNReal.ofReal_pos]
    exact Real.exp_pos _
  have h_pos : (0 : ℝ≥0∞) < ∫⁻ c : W, (expMeasure 1) ((fun x ↦ (c, x)) ⁻¹' A) ∂Q := by
    by_contra hle
    have h0 : ∫⁻ c : W, (expMeasure 1) ((fun x ↦ (c, x)) ⁻¹' A) ∂Q = 0 :=
      le_antisymm (not_lt.mp hle) bot_le
    have hae := (lintegral_eq_zero_iff (measurable_measure_prodMk_left hA)).mp h0
    obtain ⟨c, hc⟩ := (hae.and (ae_of_all _ hpos_integrand)).exists
    exact hc.2.ne' hc.1
  have h_lt : ∫⁻ c : W, (expMeasure 1) ((fun x ↦ (c, x)) ⁻¹' A) ∂Q < ⊤ :=
    (lintegral_mono fun c ↦ measure_mono (subset_univ _) |>.trans_eq measure_univ).trans_lt
      (by simp)
  exact ENNReal.toReal_pos h_pos.ne' h_lt.ne

/-- Exponential-race survival function
$\mathbb{E}_{c \sim Q}[\exp(-\max(t, 0)\rho_w(c))]$. -/
def expSurvive (P : Kernel W W) (Q : Measure W) (w : W) (t : ℝ) : ℝ :=
  ∫ c : W, Real.exp (-(max t 0 * rnDensity P Q w c)) ∂Q

/-- Definitional unfolding of `expSurvive`. -/
theorem expSurvive_def (P : Kernel W W) (Q : Measure W) (w : W) (t : ℝ) :
    expSurvive P Q w t = ∫ c : W, Real.exp (-(max t 0 * rnDensity P Q w c)) ∂Q := by rfl

theorem expSurvive_antitone (P : Kernel W W) (Q : Measure W) [IsProbabilityMeasure Q]
    (w : W) : Antitone (expSurvive P Q w) := fun t₁ t₂ hle ↦ by
  refine integral_mono ?_ ?_ fun c ↦ Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (max_le_max_right 0 hle) (rnDensity_nonneg P Q w c)))
  · exact Integrable.of_mem_Icc 0 1 (Real.measurable_exp.comp
      (measurable_const.mul (measurable_rnDensity P Q w)).neg).aemeasurable
      (ae_of_all _ fun c ↦ ⟨(Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (le_max_right _ _)
          (rnDensity_nonneg P Q w c)))⟩)
  · exact Integrable.of_mem_Icc 0 1 (Real.measurable_exp.comp
      (measurable_const.mul (measurable_rnDensity P Q w)).neg).aemeasurable
      (ae_of_all _ fun c ↦ ⟨(Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (le_max_right _ _)
          (rnDensity_nonneg P Q w c)))⟩)

theorem measurable_expSurvive (P : Kernel W W) (Q : Measure W) [IsProbabilityMeasure Q]
    (w : W) : Measurable (expSurvive P Q w) :=
  (expSurvive_antitone P Q w).measurable

theorem expSurvive_pos (P : Kernel W W) (Q : Measure W) [IsProbabilityMeasure Q]
    (w : W) (t : ℝ) : 0 < expSurvive P Q w t := by
  have hint : Integrable (fun c : W ↦ Real.exp (-(max t 0 * rnDensity P Q w c))) Q :=
    Integrable.of_mem_Icc 0 1 (Real.measurable_exp.comp
      (measurable_const.mul (measurable_rnDensity P Q w)).neg).aemeasurable
      (ae_of_all _ fun c ↦ ⟨(Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (le_max_right _ _)
          (rnDensity_nonneg P Q w c)))⟩)
  rw [expSurvive, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun c ↦ (Real.exp_pos _).le)
    hint.aestronglyMeasurable]
  have h_pos : (0 : ℝ≥0∞) < ∫⁻ c,
    ENNReal.ofReal (Real.exp (-(max t 0 * rnDensity P Q w c))) ∂Q := by
    by_contra hle
    have h0 := le_antisymm (not_lt.mp hle) bot_le
    have hae := (lintegral_eq_zero_iff (Measurable.ennreal_ofReal (Real.measurable_exp.comp
      (measurable_const.mul (measurable_rnDensity P Q w)).neg))).mp h0
    obtain ⟨c, hc⟩ := hae.exists
    exact absurd (ENNReal.ofReal_eq_zero.mp hc) (not_le.mpr (Real.exp_pos _))
  have h_lt : ∫⁻ c, ENNReal.ofReal (Real.exp (-(max t 0 * rnDensity P Q w c))) ∂Q < ⊤ :=
    (lintegral_mono fun c ↦ ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (le_max_right _ _) (rnDensity_nonneg P Q w c))))).trans_lt
      (by simp)
  exact ENNReal.toReal_pos h_pos.ne' h_lt.ne

theorem expSurvive_le_one (P : Kernel W W) (Q : Measure W) [IsProbabilityMeasure Q]
    (w : W) (t : ℝ) : expSurvive P Q w t ≤ 1 := by
  have hint : Integrable (fun c : W ↦ Real.exp (-(max t 0 * rnDensity P Q w c))) Q :=
    Integrable.of_mem_Icc 0 1 (Real.measurable_exp.comp
      (measurable_const.mul (measurable_rnDensity P Q w)).neg).aemeasurable
      (ae_of_all _ fun c ↦ ⟨(Real.exp_pos _).le,
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (le_max_right _ _)
          (rnDensity_nonneg P Q w c)))⟩)
  calc expSurvive P Q w t
      ≤ ∫ _c : W, (1 : ℝ) ∂Q := integral_mono hint (integrable_const 1) fun c ↦
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (le_max_right _ _)
            (rnDensity_nonneg P Q w c)))
    _ = 1 := by simp

private lemma expSurvive_eq_prod_measureReal (P : Kernel W W) (Q : Measure W)
    [IsProbabilityMeasure Q] (w : W) {t : ℝ} (ht : 0 ≤ t) :
    expSurvive P Q w t = (Q.prod (expMeasure 1)).real
      {p : W × ℝ | t * rnDensity P Q w p.1 < p.2 ∧ 0 < p.2} := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let A : Set (W × ℝ) := {p | t * rnDensity P Q w p.1 < p.2 ∧ 0 < p.2}
  have hA := (expSurvive_meas_and_pos P Q w t).1
  rw [expSurvive, max_eq_left ht, measureReal_def, Measure.prod_apply hA]
  have hsub : ∀ c : W, (expMeasure 1) ((fun x : ℝ ↦ (c, x)) ⁻¹' A) =
      ENNReal.ofReal (Real.exp (-(t * rnDensity P Q w c))) := fun c ↦ by
    have hnn : 0 ≤ t * rnDensity P Q w c := mul_nonneg ht (rnDensity_nonneg P Q w c)
    have hpre : (fun x : ℝ ↦ (c, x)) ⁻¹' A = Ioi (t * rnDensity P Q w c) := by
      ext x; simp only [mem_preimage, A, mem_ofPred_eq, mem_Ioi]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hnn.trans_lt h⟩⟩
    rw [hpre, TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one (t * rnDensity P Q w c)]
    simp [hnn]
  have hm : Measurable (fun c : W ↦ Real.exp (-(t * rnDensity P Q w c))) :=
    Real.measurable_exp.comp (measurable_const.mul (measurable_rnDensity P Q w)).neg
  have hint : Integrable (fun c : W ↦ Real.exp (-(t * rnDensity P Q w c))) Q :=
    Integrable.of_mem_Icc 0 1 hm.aemeasurable (ae_of_all _ fun c ↦ ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht (rnDensity_nonneg P Q w c)))⟩)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun c ↦ (Real.exp_pos _).le)
    hm.aestronglyMeasurable]
  congr 1
  exact (lintegral_congr hsub).symm

private lemma measurePreserving_prod_comm4 {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μb]
    [IsProbabilityMeasure μc] [IsProbabilityMeasure μd] :
    MeasurePreserving (fun p : (α × β) × (γ × δ) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have h1 := MeasureTheory.measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h2 := (MeasurePreserving.id μa).prod
    (MeasureTheory.measurePreserving_prodAssoc μb μc μd).symm
  have h3 := (MeasurePreserving.id μa).prod
    ((MeasureTheory.Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod
      (MeasurePreserving.id μd))
  have h4 := (MeasurePreserving.id μa).prod
    (MeasureTheory.measurePreserving_prodAssoc μc μb μd)
  have h5 := (MeasureTheory.measurePreserving_prodAssoc μa μc (μb.prod μd)).symm
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

private lemma measurePreserving_pi_prod (m : ℕ) (Q : Measure W) [IsProbabilityMeasure Q] :
    MeasurePreserving (fun p : (Fin m → W) × (Fin m → ℝ) ↦ fun j : Fin m ↦ (p.1 j, p.2 j))
      ((Measure.pi fun _ : Fin m ↦ Q).prod (Measure.pi fun _ : Fin m ↦ expMeasure 1))
      (Measure.pi fun _ : Fin m ↦ Q.prod (expMeasure 1)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  induction m with
  | zero =>
    have hm : Measurable (fun p : (Fin 0 → W) × (Fin 0 → ℝ) ↦
        fun j : Fin 0 ↦ (p.1 j, p.2 j)) := measurable_pi_iff.mpr fun j ↦ Fin.elim0 j
    refine ⟨hm, ?_⟩
    have hprob1 : IsProbabilityMeasure
        (((Measure.pi fun _ : Fin 0 ↦ Q).prod (Measure.pi fun _ : Fin 0 ↦ expMeasure 1)).map
          (fun p : (Fin 0 → W) × (Fin 0 → ℝ) ↦ fun j : Fin 0 ↦ (p.1 j, p.2 j))) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    ext s _
    by_cases h0 : (isEmptyElim : Fin 0 → W × ℝ) ∈ s
    · have hs : s = univ := eq_univ_of_forall fun x ↦ by rwa [Subsingleton.elim x isEmptyElim]
      rw [hs, measure_univ, measure_univ]
    · have hs : s = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
        rw [Subsingleton.elim x isEmptyElim] at hx; exact h0 hx
      rw [hs, measure_empty, measure_empty]
  | succ k ih =>
    let Φc := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ W) 0
    let Φe := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    let Φw := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ W × ℝ) 0
    have hc := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ Q) 0
    have he := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ expMeasure 1) 0
    have hw := (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ Q.prod (expMeasure 1)) 0).symm
    have h4 := measurePreserving_prod_comm4 Q (Measure.pi fun _ : Fin k ↦ Q)
      (expMeasure 1) (Measure.pi fun _ : Fin k ↦ expMeasure 1)
    have hmid := (MeasurePreserving.id (Q.prod (expMeasure 1))).prod ih
    have hcomp := hw.comp (hmid.comp (h4.comp (hc.prod he)))
    have hfun : (fun p : (Fin (k + 1) → W) × (Fin (k + 1) → ℝ) ↦
          fun j : Fin (k + 1) ↦ (p.1 j, p.2 j)) =
        (⇑Φw.symm) ∘ (Prod.map id (fun q : (Fin k → W) × (Fin k → ℝ) ↦ fun j ↦ (q.1 j, q.2 j))) ∘
          (fun p : (W × (Fin k → W)) × (ℝ × (Fin k → ℝ)) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) ∘
          (Prod.map Φc Φe) := by
      ext ⟨c, e⟩ j <;> rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · simp only [Φw, Φc, Φe, MeasurableEquiv.piFinSuccAbove_symm_apply,
          MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
          Fin.insertNthEquiv_apply, Function.comp_apply, Prod.map_apply, id_eq]
        rw [Fin.insertNth_apply_same]
      · simp only [Φw, Φc, Φe, MeasurableEquiv.piFinSuccAbove_symm_apply,
          MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
          Fin.insertNthEquiv_apply, Function.comp_apply, Prod.map_apply, id_eq]
        rw [← Fin.succAbove_zero, Fin.insertNth_apply_succAbove, Fin.removeNth_apply,
          Fin.removeNth_apply]
      · simp only [Φw, Φc, Φe, MeasurableEquiv.piFinSuccAbove_symm_apply,
          MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
          Fin.insertNthEquiv_apply, Function.comp_apply, Prod.map_apply, id_eq]
        rw [Fin.insertNth_apply_same]
      · simp only [Φw, Φc, Φe, MeasurableEquiv.piFinSuccAbove_symm_apply,
          MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
          Fin.insertNthEquiv_apply, Function.comp_apply, Prod.map_apply, id_eq]
        rw [← Fin.succAbove_zero, Fin.insertNth_apply_succAbove, Fin.removeNth_apply,
          Fin.removeNth_apply]
    exact hfun ▸ hcomp

private lemma integral_log_raceRank_le {m : ℕ} (hm : 1 ≤ m) (P : Kernel W W) (Q : Measure W)
    [IsProbabilityMeasure Q] (w : W) :
    ∫ p in raceGood (m + 1) P Q w,
        Real.log ((raceRank (m + 1) P Q w p.1 p.2 : ℝ) + 1)
          ∂((codebookMeasure Q (m + 1)).prod (Measure.pi fun _ : Fin (m + 1) ↦ expMeasure 1)) ≤
      ((m : ℝ) + 1) * ∫ w₀ in {x | 0 < rnDensity P Q w x}, rnDensity P Q w w₀ *
        ∫ t in Ioi (0 : ℝ), Real.exp (-(t * rnDensity P Q w w₀)) *
          (expSurvive P Q w t) ^ m *
            Real.log (1 + min (m : ℝ) ((m : ℝ) * (t * rnDensity P Q w w₀) / expSurvive P Q w t))
          ∂volume ∂Q := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  set E := Measure.pi fun _ : Fin (m + 1) ↦ expMeasure 1
  set μ := (codebookMeasure Q (m + 1)).prod E
  let rankLog : (Fin (m + 1) → W) × (Fin (m + 1) → ℝ) → ℝ := fun p ↦
    Real.log ((raceRank (m + 1) P Q w p.1 p.2 : ℝ) + 1)
  have hrank_meas : Measurable rankLog :=
    (measurable_from_top : Measurable (fun n : ℕ ↦ Real.log ((n : ℝ) + 1))).comp
      (measurable_raceRank (m + 1) P Q w)
  have hint_rank : Integrable rankLog μ :=
    Integrable.of_mem_Icc 0 (Real.log ((m : ℝ) + 1)) hrank_meas.aemeasurable (ae_of_all _ fun p ↦ by
      have hle : raceRank (m + 1) P Q w p.1 p.2 ≤ m := by
        have : (Finset.univ.filter fun j : Fin (m + 1) ↦
            p.2 j < p.2 (raceWinner (m + 1) P Q w p.1 p.2)) ⊆
            Finset.univ.erase (raceWinner (m + 1) P Q w p.1 p.2) := fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_erase.mpr ⟨fun h ↦ (h ▸ hj).false, Finset.mem_univ j⟩
        calc raceRank (m + 1) P Q w p.1 p.2 ≤
            (Finset.univ.erase (raceWinner (m + 1) P Q w p.1 p.2)).card :=
              Finset.card_le_card this
          _ = m := by simp [Finset.card_erase_of_mem]
      have h0 : (0 : ℝ) ≤ raceRank (m + 1) P Q w p.1 p.2 := Nat.cast_nonneg _
      have hle' : (raceRank (m + 1) P Q w p.1 p.2 : ℝ) ≤ m := Nat.cast_le.mpr hle
      exact Set.mem_Icc.mpr ⟨Real.log_nonneg (by linarith),
        Real.log_le_log (by linarith) (by linarith)⟩)
  have hpart : ∀ i₀ : Fin (m + 1), MeasurableSet (raceGood (m + 1) P Q w ∩
      {p | raceWinner (m + 1) P Q w p.1 p.2 = i₀}) := fun i₀ ↦
    (measurableSet_raceGood (m + 1) P Q w).inter
      ((measurable_raceWinner (m + 1) P Q w) (measurableSet_singleton i₀))
  have hunion : raceGood (m + 1) P Q w = ⋃ i₀ : Fin (m + 1),
      (raceGood (m + 1) P Q w ∩ {p | raceWinner (m + 1) P Q w p.1 p.2 = i₀}) := by
    ext p; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun i₀ : Fin (m + 1) ↦
      raceGood (m + 1) P Q w ∩ {p | raceWinner (m + 1) P Q w p.1 p.2 = i₀}) := fun i₁ i₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_iff]
    rintro p ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    exact hne (h1.symm.trans h2)
  rw [hunion, integral_iUnion hpart hdisj hint_rank.integrableOn, tsum_fintype]
  let μ₁ := Q.prod (expMeasure 1)
  let μm := Measure.pi fun _ : Fin m ↦ μ₁
  let S_target : Set ((W × ℝ) × (Fin m → W × ℝ)) :=
    {q | 0 < rnDensity P Q w q.1.1 ∧ 0 < q.1.2 ∧
      ∀ j : Fin m, (q.1.2 / rnDensity P Q w q.1.1) * rnDensity P Q w (q.2 j).1 < (q.2 j).2 ∧
        0 < (q.2 j).2}
  have hS_meas : MeasurableSet S_target := by
    have heq : S_target =
        ({q : (W × ℝ) × (Fin m → W × ℝ) | 0 < rnDensity P Q w q.1.1} ∩
          {q | 0 < q.1.2}) ∩
          ⋂ j : Fin m, ({q : (W × ℝ) × (Fin m → W × ℝ) |
            (q.1.2 / rnDensity P Q w q.1.1) * rnDensity P Q w (q.2 j).1 < (q.2 j).2} ∩
            {q | 0 < (q.2 j).2}) := by
      ext q; simp only [S_target, mem_ofPred_eq, mem_inter_iff, mem_iInter]; tauto
    rw [heq]
    have hρ0 : Measurable (fun q : (W × ℝ) × (Fin m → W × ℝ) ↦ rnDensity P Q w q.1.1) :=
      (measurable_rnDensity P Q w).comp (measurable_fst.comp measurable_fst)
    have he0 : Measurable (fun q : (W × ℝ) × (Fin m → W × ℝ) ↦ q.1.2) :=
      measurable_snd.comp measurable_fst
    have hρj : ∀ j : Fin m, Measurable (fun q : (W × ℝ) × (Fin m → W × ℝ) ↦
        rnDensity P Q w (q.2 j).1) := fun j ↦
      (measurable_rnDensity P Q w).comp
        (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd))
    have hej : ∀ j : Fin m, Measurable (fun q : (W × ℝ) × (Fin m → W × ℝ) ↦ (q.2 j).2) := fun j ↦
      measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd)
    exact ((measurableSet_lt measurable_const hρ0).inter
      (measurableSet_lt measurable_const he0)).inter
      (MeasurableSet.iInter fun j ↦
        (measurableSet_lt ((he0.div hρ0).mul (hρj j)) (hej j)).inter
          (measurableSet_lt measurable_const (hej j)))
  let f_count : (W × ℝ) × (Fin m → W × ℝ) → ℝ := fun q ↦
    Real.log (1 + ∑ j : Fin m, if (q.2 j).2 < q.1.2 then (1 : ℝ) else 0)
  have hf_meas : Measurable f_count := by
    refine Real.measurable_log.comp (measurable_const.add (Finset.measurable_sum Finset.univ
      fun j _ ↦ Measurable.ite ?_ measurable_const measurable_const))
    exact measurableSet_lt (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd))
      (measurable_snd.comp measurable_fst)
  have hf_int : Integrable f_count (μ₁.prod μm) :=
    Integrable.of_mem_Icc 0 (Real.log ((m : ℝ) + 1)) hf_meas.aemeasurable (ae_of_all _ fun q ↦ by
      have hsum_nn : (0 : ℝ) ≤ ∑ j : Fin m, if (q.2 j).2 < q.1.2 then 1 else 0 :=
        Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num
      have hsum_le : (∑ j : Fin m, if (q.2 j).2 < q.1.2 then (1 : ℝ) else 0) ≤ m := by
        calc ∑ j : Fin m, (if (q.2 j).2 < q.1.2 then (1 : ℝ) else 0)
            ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by split_ifs <;> norm_num
          _ = m := by simp
      exact ⟨Real.log_nonneg (by linarith), Real.log_le_log (by linarith) (by linarith)⟩)
  have hterm : ∀ i₀ : Fin (m + 1),
      ∫ p in raceGood (m + 1) P Q w ∩ {p | raceWinner (m + 1) P Q w p.1 p.2 = i₀},
          Real.log ((raceRank (m + 1) P Q w p.1 p.2 : ℝ) + 1) ∂μ ≤
        ∫ q in S_target, f_count q ∂(μ₁.prod μm) := by
    intro i₀
    let Φc := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ W) i₀
    let Φe := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i₀
    let Φ : (Fin (m + 1) → W) × (Fin (m + 1) → ℝ) ≃ᵐ
        (W × ℝ) × (Fin m → W × ℝ) :=
      { toFun := fun p ↦ ((p.1 i₀, p.2 i₀), fun j ↦ (Φc p.1 |>.2 j, Φe p.2 |>.2 j))
        invFun := fun q ↦ (Φc.symm (q.1.1, fun j ↦ (q.2 j).1), Φe.symm (q.1.2, fun j ↦ (q.2 j).2))
        left_inv := fun ⟨c, e⟩ ↦ by ext i <;> simp [Φc, Φe]
        right_inv := fun ⟨⟨w₀, e₀⟩, ce⟩ ↦ by ext <;> simp [Φc, Φe]
        measurable_toFun := ((measurable_pi_apply i₀).comp measurable_fst |>.prodMk
          ((measurable_pi_apply i₀).comp measurable_snd)).prodMk
          (measurable_pi_iff.mpr fun j ↦
            (((measurable_pi_apply j).comp measurable_snd).comp
              (Φc.measurable.comp measurable_fst)).prodMk
            (((measurable_pi_apply j).comp measurable_snd).comp
              (Φe.measurable.comp measurable_snd)))
        measurable_invFun := (Φc.symm.measurable.comp (measurable_fst.comp measurable_fst |>.prodMk
          (measurable_pi_iff.mpr fun j ↦
            measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)))).prodMk
          (Φe.symm.measurable.comp (measurable_snd.comp measurable_fst |>.prodMk
          (measurable_pi_iff.mpr fun j ↦
            measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd)))) }
    have hpres : MeasurePreserving Φ μ (μ₁.prod μm) := by
      have hpres1 : MeasurePreserving (Prod.map Φc Φe) μ
          ((Q.prod (Measure.pi fun _ : Fin m ↦ Q)).prod
            ((expMeasure 1).prod (Measure.pi fun _ : Fin m ↦ expMeasure 1))) := by
        dsimp only [μ]
        rw [codebookMeasure_def]
        exact (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ ↦ Q) i₀).prod
          (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ ↦ expMeasure 1) i₀)
      have hpres2 := measurePreserving_prod_comm4 Q (Measure.pi fun _ : Fin m ↦ Q)
        (expMeasure 1) (Measure.pi fun _ : Fin m ↦ expMeasure 1)
      have hpres3 := (MeasurePreserving.id μ₁).prod (measurePreserving_pi_prod m Q)
      have hcomp : (Φ : _ → _) = (Prod.map id (fun q : (Fin m → W) × (Fin m → ℝ) ↦
            fun j ↦ (q.1 j, q.2 j))) ∘
          (fun p : (W × (Fin m → W)) × (ℝ × (Fin m → ℝ)) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) ∘
          Prod.map Φc Φe := by ext ⟨c, e⟩ <;> rfl
      exact hcomp ▸ hpres3.comp (hpres2.comp hpres1)
    let Gi := raceGood (m + 1) P Q w ∩ {p | raceWinner (m + 1) P Q w p.1 p.2 = i₀}
    have hsub : Gi ⊆ Φ ⁻¹' S_target := by
      rintro ⟨c, e⟩ ⟨⟨⟨⟨i_nz, hi_nz⟩, _⟩, he_pos, _, he_dist⟩, hwin⟩
      have hi₀_nz : rnDensity P Q w (c i₀) ≠ 0 := by
        intro hi0
        have hle := apply_le_firstArgmax
          (fun i ↦ orcScore P Q w (c i) (-Real.log (e i))) i_nz
        change orcScore P Q w (c i_nz) (-Real.log (e i_nz)) ≤
          orcScore P Q w (c (raceWinner (m + 1) P Q w c e))
            (-Real.log (e (raceWinner (m + 1) P Q w c e))) at hle
        rw [show raceWinner (m + 1) P Q w c e = i₀ from hwin] at hle
        simp only [orcScore_def, hi0, hi_nz, ↓reduceIte] at hle
        exact not_le_of_gt (WithBot.bot_lt_coe _) hle
      have hi₀_pos : 0 < rnDensity P Q w (c i₀) :=
        lt_of_le_of_ne (rnDensity_nonneg P Q w (c i₀)) (Ne.symm hi₀_nz)
      refine ⟨hi₀_pos, he_pos i₀, fun j ↦ ⟨?_, ?_⟩⟩
      · have hej_eq : (Φ (c, e)).2 j = (c (i₀.succAbove j), e (i₀.succAbove j)) := by
          simp only [Φ, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Φc, Φe,
            MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
            Fin.removeNth_apply]
        rw [hej_eq]
        dsimp only [Φ]
        by_cases hj0 : rnDensity P Q w (c (i₀.succAbove j)) = 0
        · simp [hj0, he_pos (i₀.succAbove j)]
        · have hρj_pos : 0 < rnDensity P Q w (c (i₀.succAbove j)) :=
            lt_of_le_of_ne (rnDensity_nonneg P Q w _) (Ne.symm hj0)
          have hle : orcScore P Q w (c (i₀.succAbove j)) (-Real.log (e (i₀.succAbove j))) ≤
              orcScore P Q w (c i₀) (-Real.log (e i₀)) := by
            have h := apply_le_firstArgmax
              (fun i ↦ orcScore P Q w (c i) (-Real.log (e i))) (i₀.succAbove j)
            change _ ≤ orcScore P Q w (c (raceWinner (m + 1) P Q w c e))
              (-Real.log (e (raceWinner (m + 1) P Q w c e))) at h
            rwa [show raceWinner (m + 1) P Q w c e = i₀ from hwin] at h
          have h1 := orcScore_neg_log_le_iff (rnDensity_nonneg P Q w _) (rnDensity_nonneg P Q w _)
            (he_pos (i₀.succAbove j)) (he_pos i₀) |>.mp (by simpa [orcScore_def] using hle)
          simp only [expTimeScore_def, hj0, hi₀_nz, ↓reduceIte, WithTop.coe_le_coe] at h1
          have hlt : e i₀ / rnDensity P Q w (c i₀) <
              e (i₀.succAbove j) / rnDensity P Q w (c (i₀.succAbove j)) :=
            lt_of_le_of_ne h1 (he_dist i₀ (i₀.succAbove j) (Fin.succAbove_ne i₀ j).symm hi₀_nz hj0)
          exact (lt_div_iff₀ hρj_pos).mp hlt
      · have hej2 : ((Φ (c, e)).2 j).2 = e (i₀.succAbove j) := by
          simp only [Φ, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Φe,
            MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
            Fin.removeNth_apply]
        rw [hej2]
        exact he_pos (i₀.succAbove j)
    have heq_on : EqOn (fun p : (Fin (m + 1) → W) × (Fin (m + 1) → ℝ) ↦
          Real.log ((raceRank (m + 1) P Q w p.1 p.2 : ℝ) + 1))
        (fun p ↦ f_count (Φ p)) Gi := by
      rintro ⟨c, e⟩ ⟨_, hwin⟩
      dsimp only [f_count]
      have hcard : (raceRank (m + 1) P Q w c e : ℝ) =
          ∑ j : Fin m, if ((Φ (c, e)).2 j).2 < (Φ (c, e)).1.2 then (1 : ℝ) else 0 := by
        rw [raceRank, hwin]
        have hfin : (Finset.univ.filter fun k : Fin (m + 1) ↦ e k < e i₀).card =
            (Finset.univ.filter fun j : Fin m ↦ e (i₀.succAbove j) < e i₀).card := by
          refine Finset.card_bij (fun k hk ↦ ?_) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
            (fun j hj ↦ ⟨i₀.succAbove j, ?_, ?_⟩)
          · have hne : k ≠ i₀ := fun h ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; exact (h ▸ hk).false
            exact Classical.choose (Fin.exists_succAbove_eq hne)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            have hne : k ≠ i₀ := fun h ↦ (h ▸ hk).false
            rwa [Classical.choose_spec (Fin.exists_succAbove_eq hne)]
          · have hk1 : k₁ ≠ i₀ := fun h ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁
              rw [h] at hk₁
              exact hk₁.false
            have hk2 : k₂ ≠ i₀ := fun h ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₂
              rw [h] at hk₂
              exact hk₂.false
            have h1 := Classical.choose_spec (Fin.exists_succAbove_eq hk1)
            have h2 := Classical.choose_spec (Fin.exists_succAbove_eq hk2)
            rw [← h1, ← h2, h]
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
          · exact Fin.succAbove_right_injective (Classical.choose_spec
              (Fin.exists_succAbove_eq (Fin.succAbove_ne i₀ j)))
        rw [hfin, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hej : ((Φ (c, e)).2 j).2 = e (i₀.succAbove j) := by
          simp only [Φ, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Φe,
            MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
            Fin.removeNth_apply]
        have he1 : (Φ (c, e)).1.2 = e i₀ := rfl
        rw [hej, he1]; split_ifs <;> simp
      rw [hcard, add_comm]
    have hpre_eq : ∫ p in Φ ⁻¹' S_target, f_count (Φ p) ∂μ =
        ∫ q in S_target, f_count q ∂(μ₁.prod μm) :=
      hpres.setIntegral_preimage_emb Φ.measurableEmbedding f_count S_target
    calc ∫ p in Gi, Real.log ((raceRank (m + 1) P Q w p.1 p.2 : ℝ) + 1) ∂μ
        = ∫ p in Gi, f_count (Φ p) ∂μ := setIntegral_congr_fun (hpart i₀) heq_on
      _ ≤ ∫ p in Φ ⁻¹' S_target, f_count (Φ p) ∂μ := by
          refine setIntegral_mono_set ?_ (ae_of_all _ fun p ↦ ?_)
            (Filter.Eventually.of_forall fun p hp ↦ hsub hp)
          · exact (hpres.integrable_comp_of_integrable hf_int).integrableOn
          · have hsum_nn : (0 : ℝ) ≤ ∑ j : Fin m, if ((Φ p).2 j).2 < (Φ p).1.2 then 1 else 0 :=
              Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num
            exact Real.log_nonneg (by linarith)
      _ = ∫ q in S_target, f_count q ∂(μ₁.prod μm) := hpre_eq
  -- Evaluate the common RHS integral over S_target
  have hrhs_eq : ∫ q in S_target, f_count q ∂(μ₁.prod μm) ≤
      ∫ w₀ in {x | 0 < rnDensity P Q w x}, rnDensity P Q w w₀ *
        ∫ t in Ioi (0 : ℝ), Real.exp (-(t * rnDensity P Q w w₀)) *
          (expSurvive P Q w t) ^ m *
            Real.log (1 + min (m : ℝ) ((m : ℝ) * (t * rnDensity P Q w w₀) / expSurvive P Q w t))
          ∂volume ∂Q := by
    rw [← integral_indicator hS_meas, integral_prod _ (hf_int.indicator hS_meas)]
    have hinner : ∀ (w₀ : W) (e₀ : ℝ),
        ∫ ce : Fin m → W × ℝ, S_target.indicator f_count ((w₀, e₀), ce) ∂μm ≤
          if 0 < rnDensity P Q w w₀ ∧ 0 < e₀ then
            (expSurvive P Q w (e₀ / rnDensity P Q w w₀)) ^ m *
              Real.log (1 + min (m : ℝ) ((m : ℝ) * e₀ /
                expSurvive P Q w (e₀ / rnDensity P Q w w₀)))
          else 0 := by
      intro w₀ e₀
      by_cases hwe : 0 < rnDensity P Q w w₀ ∧ 0 < e₀
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hwe h]
        set t := e₀ / rnDensity P Q w w₀
        have ht_nn : 0 ≤ t := div_nonneg hwe.2.le hwe.1.le
        let At : Set (W × ℝ) := {p | t * rnDensity P Q w p.1 < p.2 ∧ 0 < p.2}
        have hAt_meas := (expSurvive_meas_and_pos P Q w t).1
        have hSval_pos : 0 < expSurvive P Q w t := by
          rw [expSurvive_eq_prod_measureReal P Q w ht_nn]
          exact (expSurvive_meas_and_pos P Q w t).2
        have hSval_enn : μ₁ At = ENNReal.ofReal (expSurvive P Q w t) := by
          rw [expSurvive_eq_prod_measureReal P Q w ht_nn, measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top μ₁ At)]
        have hSval_ne0 : μ₁ At ≠ 0 := by
          rw [hSval_enn]; exact (ENNReal.ofReal_pos.mpr hSval_pos).ne'
        have hSval_ne_top : μ₁ At ≠ ⊤ := measure_ne_top μ₁ At
        have hind_eq : (fun ce : Fin m → W × ℝ ↦ S_target.indicator f_count ((w₀, e₀), ce)) =
            {ce : Fin m → W × ℝ | ∀ j, ce j ∈ At}.indicator
              (fun ce ↦ f_count ((w₀, e₀), ce)) := by
          ext ce
          by_cases hmem : ∀ j, ce j ∈ At
          · have hmem' : ((w₀, e₀), ce) ∈ S_target := ⟨hwe.1, hwe.2, hmem⟩
            rw [indicator_of_mem hmem', indicator_of_mem hmem]
          · have hmem' : ((w₀, e₀), ce) ∉ S_target := fun h ↦ hmem h.2.2
            rw [indicator_of_notMem hmem', indicator_of_notMem hmem]
        rw [hind_eq]
        have hAt_set : MeasurableSet {ce : Fin m → W × ℝ | ∀ j, ce j ∈ At} := by
          rw [show {ce : Fin m → W × ℝ | ∀ j, ce j ∈ At} = Set.pi Set.univ (fun _ ↦ At) by
            ext; simp]
          exact MeasurableSet.univ_pi fun _ ↦ hAt_meas
        rw [integral_indicator hAt_set]
        let νt : Measure (W × ℝ) := (μ₁ At)⁻¹ • μ₁.restrict At
        have hνt_prob : IsProbabilityMeasure νt := ⟨by
          rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
            ENNReal.inv_mul_cancel hSval_ne0 hSval_ne_top]⟩
        let νtm := Measure.pi fun _ : Fin m ↦ νt
        have hpi_eq : νtm = ((μ₁ At)⁻¹ ^ m) • μm.restrict {ce : Fin m → W × ℝ | ∀ j, ce j ∈ At} :=
          measure_pi_smul_restrict μ₁ hAt_meas (μ₁ At)⁻¹ (ENNReal.inv_ne_top.mpr hSval_ne0)
        have hrest_eq : μm.restrict {ce : Fin m → W × ℝ | ∀ j, ce j ∈ At} =
            (μ₁ At) ^ m • νtm := by
          rw [hpi_eq, smul_smul, ← mul_pow,
            ENNReal.mul_inv_cancel hSval_ne0 hSval_ne_top, one_pow, one_smul]
        rw [hrest_eq, integral_smul_measure, ENNReal.toReal_pow, hSval_enn,
          ENNReal.toReal_ofReal hSval_pos.le]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hSval_pos.le m)
        -- Jensen on log over probability measure νtm
        let Xsum : (Fin m → W × ℝ) → ℝ := fun ce ↦
          1 + ∑ j : Fin m, if (ce j).2 < e₀ then (1 : ℝ) else 0
        have hterm_int : ∀ j : Fin m, Integrable (fun ce : Fin m → W × ℝ ↦
            if (ce j).2 < e₀ then (1 : ℝ) else 0) νtm := fun j ↦
          Integrable.of_mem_Icc 0 1 (Measurable.ite (measurableSet_lt (measurable_snd.comp
            (measurable_pi_apply j)) measurable_const) measurable_const
            measurable_const).aemeasurable (ae_of_all _ fun ce ↦
              Set.mem_Icc.mpr (by split_ifs <;> norm_num))
        have hsum_int : Integrable (fun ce : Fin m → W × ℝ ↦
            ∑ j : Fin m, if (ce j).2 < e₀ then (1 : ℝ) else 0) νtm :=
          Integrable.of_mem_Icc 0 (m : ℝ) (Finset.measurable_sum Finset.univ fun j _ ↦
            Measurable.ite (measurableSet_lt (measurable_snd.comp (measurable_pi_apply j))
              measurable_const) measurable_const measurable_const).aemeasurable
            (ae_of_all _ fun ce ↦ Set.mem_Icc.mpr ⟨Finset.sum_nonneg fun j _ ↦ by
              split_ifs <;> norm_num, by
              calc ∑ j : Fin m, (if (ce j).2 < e₀ then (1 : ℝ) else 0)
                  ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
                    split_ifs <;> norm_num
                _ = m := by simp⟩)
        have hX_int : Integrable Xsum νtm := (integrable_const 1).add hsum_int
        have hX_meas : Measurable Xsum :=
          measurable_const.add (Finset.measurable_sum Finset.univ fun j _ ↦
            Measurable.ite (measurableSet_lt
              (measurable_snd.comp (measurable_pi_apply j)) measurable_const)
              measurable_const measurable_const)
        have hlogX_int : Integrable (Real.log ∘ Xsum) νtm :=
          Integrable.of_mem_Icc 0 (Real.log ((m : ℝ) + 1))
            (Real.measurable_log.comp hX_meas).aemeasurable (ae_of_all _ fun ce ↦ by
              have h0 : (0 : ℝ) ≤ ∑ j : Fin m, if (ce j).2 < e₀ then 1 else 0 :=
                Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num
              have hm1 : (∑ j : Fin m, if (ce j).2 < e₀ then (1 : ℝ) else 0) ≤ m := by
                calc ∑ j : Fin m, (if (ce j).2 < e₀ then (1 : ℝ) else 0)
                    ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
                      split_ifs <;> norm_num
                  _ = m := by simp
              exact Set.mem_Icc.mpr ⟨Real.log_nonneg (by linarith),
                Real.log_le_log (by linarith) (by linarith)⟩)
        have hjensen := (strictConcaveOn_log_Ioi.concaveOn.subset (Ici_subset_Ioi.mpr zero_lt_one)
          (convex_Ici 1)).le_map_integral (continuousOn_log.mono
            ((Ici_subset_Ioi.mpr zero_lt_one).trans fun x hx ↦ ne_of_gt hx)) isClosed_Ici
          (ae_of_all _ fun ce ↦ show (1 : ℝ) ≤ Xsum ce by
            have : (0 : ℝ) ≤ ∑ j : Fin m, if (ce j).2 < e₀ then 1 else 0 :=
              Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num
            linarith)
          hX_int hlogX_int
        have hX_eq : ∫ ce, Xsum ce ∂νtm = 1 + ∑ j : Fin m,
            ∫ ce, (if (ce j).2 < e₀ then (1 : ℝ) else 0) ∂νtm := by
          dsimp only [Xsum]
          rw [integral_add (integrable_const 1) hsum_int, integral_const, probReal_univ, one_smul,
            MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hterm_int j]
        refine hjensen.trans (Real.log_le_log (by
          have : 0 ≤ ∑ j : Fin m, ∫ ce, (if (ce j).2 < e₀ then (1 : ℝ) else 0) ∂νtm :=
            Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ce ↦ by split_ifs <;> norm_num
          linarith [hX_eq]) ?_)
        rw [hX_eq]
        have hcoord : ∀ j : Fin m,
            ∫ ce, (if (ce j).2 < e₀ then (1 : ℝ) else 0) ∂νtm =
              νt.real {q : W × ℝ | q.2 < e₀} := by
          intro j
          have hpres_j := MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ νt) j
          have hind_m : Measurable (fun q : W × ℝ ↦ if q.2 < e₀ then (1 : ℝ) else 0) :=
            Measurable.ite (measurableSet_lt measurable_snd measurable_const)
              measurable_const measurable_const
          have hset : (fun q : W × ℝ ↦ if q.2 < e₀ then (1 : ℝ) else 0) =
              {q : W × ℝ | q.2 < e₀}.indicator (fun _ ↦ (1 : ℝ)) := by
            ext q; simp [Set.indicator]
          have him : ∫ ce, (if (ce j).2 < e₀ then (1 : ℝ) else 0) ∂νtm =
              ∫ q, (if q.2 < e₀ then (1 : ℝ) else 0) ∂(νtm.map (Function.eval j)) :=
            (integral_map (φ := Function.eval j)
              (f := fun q : W × ℝ ↦ if q.2 < e₀ then (1 : ℝ) else 0)
              (measurable_pi_apply j).aemeasurable
              (by rw [hpres_j.map_eq]; exact hind_m.aestronglyMeasurable)).symm
          rw [him, hpres_j.map_eq, hset,
            integral_indicator (measurableSet_lt measurable_snd measurable_const),
            setIntegral_const, smul_eq_mul, mul_one]
        simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hp_le1 : νt.real {q : W × ℝ | q.2 < e₀} ≤ 1 :=
          (measureReal_mono (subset_univ _)).trans_eq probReal_univ
        have hp_lee : νt.real {q : W × ℝ | q.2 < e₀} ≤ e₀ / expSurvive P Q w t := by
          rw [measureReal_def, smul_apply, smul_eq_mul,
            Measure.restrict_apply (measurableSet_lt measurable_snd measurable_const),
            ENNReal.toReal_mul, ENNReal.toReal_inv, hSval_enn,
            ENNReal.toReal_ofReal hSval_pos.le, inv_mul_eq_div]
          refine div_le_div_of_nonneg_right ?_ hSval_pos.le
          have hsub_u : {q : W × ℝ | q.2 < e₀} ∩ At ⊆ (univ : Set W) ×ˢ (Ioi e₀)ᶜ := by
            rintro ⟨c', x⟩ ⟨hx, _⟩; exact ⟨mem_univ _, not_lt.mpr (le_of_lt hx)⟩
          calc (μ₁ ({q : W × ℝ | q.2 < e₀} ∩ At)).toReal
              ≤ (μ₁ ((univ : Set W) ×ˢ (Ioi e₀)ᶜ)).toReal :=
                ENNReal.toReal_mono (measure_ne_top μ₁ _) (measure_mono hsub_u)
            _ = 1 - Real.exp (-e₀) := by
                rw [Measure.prod_prod, measure_univ, one_mul,
                  measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ,
                  TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one e₀, one_mul,
                  ite_eq_left_iff.mpr (fun h ↦ absurd hwe.2.le h), ENNReal.toReal_sub_of_le
                    (ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by linarith)))
                    ENNReal.one_ne_top,
                  ENNReal.toReal_one, ENNReal.toReal_ofReal (Real.exp_pos _).le]
            _ ≤ e₀ := by linarith [Real.add_one_le_exp (-e₀)]
        refine add_le_add le_rfl (le_min ?_ ?_)
        · exact mul_le_of_le_one_right (Nat.cast_nonneg m) hp_le1
        · calc (m : ℝ) * νt.real {q : W × ℝ | q.2 < e₀}
              ≤ (m : ℝ) * (e₀ / expSurvive P Q w t) :=
                mul_le_mul_of_nonneg_left hp_lee (Nat.cast_nonneg m)
            _ = (m : ℝ) * e₀ / expSurvive P Q w t := (mul_div_assoc _ _ _).symm
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwe]
        have hzero : ∀ ce : Fin m → W × ℝ, S_target.indicator f_count ((w₀, e₀), ce) = 0 := fun ce ↦
          indicator_of_notMem (fun (h : ((w₀, e₀), ce) ∈ S_target) ↦ hwe ⟨h.1, h.2.1⟩) _
        simp_rw [hzero, integral_zero, le_rfl]
    -- Combine outer μ₁ integral and change variables e₀ = ρ * t
    have houter_int : Integrable (fun p : W × ℝ ↦
        ∫ ce : Fin m → W × ℝ, S_target.indicator f_count (p, ce) ∂μm) μ₁ :=
      (hf_int.indicator hS_meas).integral_prod_left
    let g_outer : W × ℝ → ℝ := fun p ↦
      if 0 < rnDensity P Q w p.1 ∧ 0 < p.2 then
        (expSurvive P Q w (p.2 / rnDensity P Q w p.1)) ^ m *
          Real.log (1 + min (m : ℝ) ((m : ℝ) * p.2 /
            expSurvive P Q w (p.2 / rnDensity P Q w p.1)))
      else 0
    have hS_meas1 : Measurable (expSurvive P Q w) := measurable_expSurvive P Q w
    have hg_meas : Measurable g_outer := by
      have hcond : MeasurableSet {p : W × ℝ | 0 < rnDensity P Q w p.1 ∧ 0 < p.2} :=
        (measurableSet_lt measurable_const
          ((measurable_rnDensity P Q w).comp measurable_fst)).inter
          (measurableSet_lt measurable_const measurable_snd)
      have hratio : Measurable (fun p : W × ℝ ↦ p.2 / rnDensity P Q w p.1) :=
        measurable_snd.div ((measurable_rnDensity P Q w).comp measurable_fst)
      have hScomp := hS_meas1.comp hratio
      exact Measurable.ite hcond
        ((hScomp.pow_const m).mul (Real.measurable_log.comp (measurable_const.add
          (measurable_const.min ((measurable_const.mul measurable_snd).div hScomp)))))
        measurable_const
    have hg_int : Integrable g_outer μ₁ :=
      Integrable.of_mem_Icc 0 (Real.log ((m : ℝ) + 1)) hg_meas.aemeasurable
        (ae_of_all _ fun p ↦ by
          dsimp only [g_outer]
          split_ifs with hp
          · have hS0 := (expSurvive_pos P Q w (p.2 / rnDensity P Q w p.1)).le
            have hS1 := expSurvive_le_one P Q w (p.2 / rnDensity P Q w p.1)
            have hmin_nn : 0 ≤ min (m : ℝ) ((m : ℝ) * p.2 /
                expSurvive P Q w (p.2 / rnDensity P Q w p.1)) :=
              le_min (Nat.cast_nonneg m) (div_nonneg (mul_nonneg (Nat.cast_nonneg m) hp.2.le) hS0)
            have hmin_le := min_le_left (m : ℝ)
              ((m : ℝ) * p.2 / expSurvive P Q w (p.2 / rnDensity P Q w p.1))
            refine Set.mem_Icc.mpr ⟨mul_nonneg (pow_nonneg hS0 m)
              (Real.log_nonneg (by linarith)), ?_⟩
            calc (expSurvive P Q w _) ^ m * Real.log (1 + min _ _)
                ≤ 1 * Real.log (1 + (m : ℝ)) := mul_le_mul (pow_le_one₀ hS0 hS1)
                    (Real.log_le_log (by linarith) (by linarith))
                    (Real.log_nonneg (by linarith)) zero_le_one
              _ = Real.log ((m : ℝ) + 1) := by rw [one_mul, add_comm]
          · exact Set.mem_Icc.mpr ⟨le_rfl,
              Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])⟩)
    have houter_le : ∫ p : W × ℝ, ∫ ce : Fin m → W × ℝ,
          S_target.indicator f_count (p, ce) ∂μm ∂μ₁ ≤ ∫ p : W × ℝ, g_outer p ∂μ₁ :=
      integral_mono houter_int hg_int fun ⟨w₀, e₀⟩ ↦ hinner w₀ e₀
    have hg_prod : ∫ p : W × ℝ, g_outer p ∂μ₁ =
        ∫ w₀ in {x | 0 < rnDensity P Q w x}, rnDensity P Q w w₀ *
          ∫ t in Ioi (0 : ℝ), Real.exp (-(t * rnDensity P Q w w₀)) *
            (expSurvive P Q w t) ^ m *
              Real.log (1 + min (m : ℝ) ((m : ℝ) * (t * rnDensity P Q w w₀) / expSurvive P Q w t))
            ∂volume ∂Q := by
      rw [integral_prod _ hg_int]
      have hw_split : (fun w₀ : W ↦ ∫ e₀ : ℝ, g_outer (w₀, e₀) ∂(expMeasure 1)) =
          {x | 0 < rnDensity P Q w x}.indicator (fun w₀ ↦ rnDensity P Q w w₀ *
            ∫ t in Ioi (0 : ℝ), Real.exp (-(t * rnDensity P Q w w₀)) *
              (expSurvive P Q w t) ^ m *
                Real.log (1 + min (m : ℝ) ((m : ℝ) * (t * rnDensity P Q w w₀) / expSurvive P Q w t))
              ∂volume) := by
        ext w₀
        by_cases hw₀ : 0 < rnDensity P Q w w₀
        · rw [indicator_of_mem hw₀, TauCeti.Probability.integral_expMeasure_eq_integral_Ioi
            zero_lt_one]
          simp only [one_mul, smul_eq_mul]
          have h_e0 : ∫ e₀ in Ioi (0 : ℝ), Real.exp (-e₀) * g_outer (w₀, e₀) =
              ∫ e₀ in Ioi (0 : ℝ), Real.exp (-e₀) *
                ((expSurvive P Q w (e₀ / rnDensity P Q w w₀)) ^ m *
                  Real.log (1 + min (m : ℝ) ((m : ℝ) * e₀ /
                    expSurvive P Q w (e₀ / rnDensity P Q w w₀)))) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun e₀ he₀ ↦ ?_
            simp [g_outer, hw₀, mem_Ioi.mp he₀]
          rw [h_e0]
          let ψ : ℝ → ℝ := fun e₀ ↦ Real.exp (-e₀) *
            ((expSurvive P Q w (e₀ / rnDensity P Q w w₀)) ^ m *
              Real.log (1 + min (m : ℝ) ((m : ℝ) * e₀ /
                expSurvive P Q w (e₀ / rnDensity P Q w w₀))))
          have hcov := MeasureTheory.integral_comp_mul_left_Ioi' ψ 0 hw₀
          rw [mul_zero] at hcov
          rw [← hcov, smul_eq_mul]
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          dsimp only [ψ]
          rw [mul_div_cancel_left₀ _ hw₀.ne', mul_comm (rnDensity P Q w w₀) t]
          ring
        · rw [indicator_of_notMem hw₀]
          have h0 : ∀ e₀ : ℝ, g_outer (w₀, e₀) = 0 := fun e₀ ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h.1 hw₀
          simp [h0]
      rw [hw_split,
        integral_indicator (measurableSet_lt measurable_const (measurable_rnDensity P Q w))]
    exact houter_le.trans_eq hg_prod
  calc ∑ i₀ : Fin (m + 1), _ ≤ ∑ _i₀ : Fin (m + 1), ∫ q in S_target, f_count q ∂(μ₁.prod μm) :=
      Finset.sum_le_sum fun i₀ _ ↦ hterm i₀
    _ = ((m : ℝ) + 1) * ∫ q in S_target, f_count q ∂(μ₁.prod μm) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hrhs_eq (by positivity)


/-- **Finite-$M$ Conditional Jensen Upper Bound on Expected ORC Log-Rank**: for any $m \ge 1$,
$$\mathbb{E}_{K \sim \mathrm{orcIndexLaw}(m+1)}[\log(K + 1)] \le
(m + 1) \int_{\{\rho > 0\}} \rho(w_0) \int_0^\infty e^{-t \rho(w_0)} S(t)^m
\log\left(1 + \min\left(m, \frac{m t \rho(w_0)}{S(t)}\right)\right)\,dt\,dQ(w_0)
+ Q(\{\rho = 0\})^{m+1} \log(m + 1).$$ -/
theorem integral_log_orcIndexLaw_le_expSurvive {m : ℕ} (hm : 1 ≤ m) (P : Kernel W W)
    (Q : Measure W) [IsProbabilityMeasure Q] (w : W) :
    ∫ k : Fin (m + 1), Real.log ((k : ℝ) + 1) ∂(orcIndexLaw P Q w) ≤
      ((m : ℝ) + 1) * ∫ w₀ in {x | 0 < rnDensity P Q w x}, rnDensity P Q w w₀ *
        ∫ t in Ioi (0 : ℝ), Real.exp (-(t * rnDensity P Q w w₀)) *
          (expSurvive P Q w t) ^ m *
            Real.log (1 + min (m : ℝ) ((m : ℝ) * (t * rnDensity P Q w w₀) / expSurvive P Q w t))
          ∂volume ∂Q +
      (Q.real {x | rnDensity P Q w x = 0}) ^ (m + 1) * Real.log ((m : ℝ) + 1) := by
  refine (integral_log_orcIndexLaw_le_raceRank (M := m + 1) P Q w).trans ?_
  have hle := integral_log_raceRank_le hm P Q w
  push_cast at hle ⊢
  linarith

end ExpectedLogRankRace

end Papers.arxiv_2406_08193

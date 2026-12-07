module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Kaushik, "Cyclicity Analysis of the
   Ornstein-Uhlenbeck Process", arXiv:2409.12102v1, https://arxiv.org/abs/2409.12102. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12102.SDEDefs

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Probability.Finance.SimpleStrategy.Approximation

/-!
# Shifted Filtrations, Itô-Integral Shift/Locality, and Eventwise `L²` Stability

This module provides time-shifted filtration and Itô-integral infrastructure together with
eventwise `L²` Grönwall stability for strong `L²` SDE solutions on `ℱ 0`-measurable events, used
in proving the Markov property in `SDEMarkov.lean`.

## Main declarations

- **Shifted filtration & Itô-integral shift/locality**: `shiftedFiltration`,
  `isStronglyPredictable_shift`, `brownianIntegrable_shift`, `itoIntegral_ite_mem_zero_indist`,
  `itoIntegral_shift_indist`, `itoIntegral_mono_filtration_indist`.
- **Shifted SDE solutions & `L²` stability**: `isSDESolution_shift`, `sde_L2_sub_le_on_event`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_12102

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Shifted Filtration, `BrownianIntegrable` Shift, and `itoIntegral` Locality/Shift -/

section ShiftedIto

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Time-shifted filtration `(shiftedFiltration ℱ s) u = ℱ (s + u)`. -/
@[expose]
def shiftedFiltration (ℱ : Filtration ℝ≥0 mΩ) (s : ℝ≥0) : Filtration ℝ≥0 mΩ :=
  ℱ.comp (Monotone.const_add monotone_id s)

/-- Definitional evaluation of `shiftedFiltration`. -/
@[simp, grind =]
theorem shiftedFiltration_apply (ℱ : Filtration ℝ≥0 mΩ) (s u : ℝ≥0) :
    shiftedFiltration ℱ s u = ℱ (s + u) :=
  Filtration.comp_apply ℱ (Monotone.const_add monotone_id s) u

private lemma measurable_add_left_predictable (ℱ : Filtration ℝ≥0 mΩ) (s : ℝ≥0) :
    Measurable[(shiftedFiltration ℱ s).predictable, ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ (s + p.1, p.2)) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := (shiftedFiltration ℱ s).predictable
  refine measurable_generateFrom fun t ht ↦ ?_
  have hbot : (⊥ : ℝ≥0) = 0 := rfl
  rcases ht with ⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩
  · by_cases hs : s = 0
    · subst hs
      have hpre : (fun p : ℝ≥0 × Ω ↦ (0 + p.1, p.2)) ⁻¹' (({(0 : ℝ≥0)} : Set ℝ≥0) ×ˢ A) =
          ({(0 : ℝ≥0)} : Set ℝ≥0) ×ˢ A := by
        ext ⟨r, ω⟩; simp
      rw [hbot, hpre]
      have hA' : MeasurableSet[(shiftedFiltration ℱ 0) ⊥] A := by
        change MeasurableSet[(shiftedFiltration ℱ 0) 0] A
        rw [shiftedFiltration_apply, zero_add]
        exact hA
      exact MeasurableSpace.measurableSet_generateFrom <| Or.inl ⟨A, hA', rfl⟩
    · have hpre : (fun p : ℝ≥0 × Ω ↦ (s + p.1, p.2)) ⁻¹' (({(0 : ℝ≥0)} : Set ℝ≥0) ×ˢ A) = ∅ := by
        ext ⟨r, ω⟩; simp [hs]
      rw [hbot, hpre]
      exact MeasurableSet.empty
  · by_cases hi : i < s
    · have hpre : (fun p : ℝ≥0 × Ω ↦ (s + p.1, p.2)) ⁻¹' (Set.Ioi i ×ˢ A) =
          (({(0 : ℝ≥0)} : Set ℝ≥0) ×ˢ A) ∪ (Set.Ioi (0 : ℝ≥0) ×ˢ A) := by
        ext ⟨r, ω⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, Set.mem_union,
          Set.mem_singleton_iff, pos_iff_ne_zero]
        constructor
        · intro ⟨_, hω⟩
          by_cases hr : r = 0
          · exact Or.inl ⟨hr, hω⟩
          · exact Or.inr ⟨hr, hω⟩
        · rintro (⟨_, hω⟩ | ⟨_, hω⟩)
          · exact ⟨lt_of_lt_of_le hi le_self_add, hω⟩
          · exact ⟨lt_of_lt_of_le hi le_self_add, hω⟩
      rw [hpre]
      have hA0 : MeasurableSet[(shiftedFiltration ℱ s) 0] A := by
        rw [shiftedFiltration_apply, add_zero]
        exact ℱ.mono hi.le _ hA
      exact (MeasurableSpace.measurableSet_generateFrom <| Or.inl ⟨A, hA0, rfl⟩).union
        (MeasurableSpace.measurableSet_generateFrom <| Or.inr ⟨0, A, hA0, rfl⟩)
    · have hsi : s ≤ i := le_of_not_gt hi
      have hpre : (fun p : ℝ≥0 × Ω ↦ (s + p.1, p.2)) ⁻¹' (Set.Ioi i ×ˢ A) =
          Set.Ioi (i - s) ×ˢ A := by
        ext ⟨r, ω⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi]
        rw [add_comm s r, ← tsub_lt_iff_right hsi]
      rw [hpre]
      have hA' : MeasurableSet[(shiftedFiltration ℱ s) (i - s)] A := by
        rw [shiftedFiltration_apply, add_tsub_cancel_of_le hsi]
        exact hA
      exact MeasurableSpace.measurableSet_generateFrom <| Or.inr ⟨i - s, A, hA', rfl⟩

/-- Time-shifting a strongly `ℱ`-predictable process yields a strongly `(shiftedFiltration ℱ s)`-
predictable process. -/
theorem isStronglyPredictable_shift {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyPredictable ℱ H) (s : ℝ≥0) :
    IsStronglyPredictable (shiftedFiltration ℱ s) (fun r ω ↦ H (s + r) ω) :=
  hH.comp_measurable (measurable_add_left_predictable ℱ s)

private lemma map_coe_nnvolume_Ioc (a b : ℝ≥0) :
    Measure.map NNReal.toReal (nnvolume.restrict (Set.Ioc a b)) =
      volume.restrict (Set.Ioc (a : ℝ) (b : ℝ)) := by
  by_cases hab : a ≤ b
  · have hsub : Set.Ioc a b = NNReal.toReal ⁻¹' Set.Ioc (a : ℝ) (b : ℝ) := by
      ext r; simp [Set.mem_Ioc]
    have hres : nnvolume.restrict (Set.Ioc a b) = (timeMeasure b).restrict (Set.Ioc a b) := by
      rw [timeMeasure_eq_nnvolume_restrict, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_left (zero_le : 0 ≤ a))]
    rw [hres, hsub,
      ← Measure.restrict_map NNReal.continuous_coe.measurable
        (measurableSet_Ioc : MeasurableSet (Set.Ioc (a : ℝ) b)),
      map_coe_timeMeasure b, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_left a.coe_nonneg)]
  · have h1 : Set.Ioc a b = ∅ := Set.Ioc_eq_empty (fun h ↦ hab h.le)
    have h2 : Set.Ioc (a : ℝ) (b : ℝ) = ∅ :=
      Set.Ioc_eq_empty (fun h ↦ hab (NNReal.coe_lt_coe.mp h).le)
    rw [h1, h2, Measure.restrict_empty, Measure.restrict_empty, Measure.map_zero]

private lemma lintegral_comp_add_left_timeMeasure_le (s T : ℝ≥0) {g : ℝ≥0 → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ r, g (s + r) ∂(timeMeasure T) ≤ ∫⁻ u, g u ∂(timeMeasure (s + T)) := by
  have h1 : ∫⁻ r, g (s + r) ∂(timeMeasure T) =
      ∫⁻ x : ℝ, g ((s : ℝ) + x).toNNReal ∂(volume.restrict (Set.Ioc 0 (T : ℝ))) := by
    rw [← map_coe_timeMeasure T,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.lintegral_map]
    refine lintegral_congr fun r ↦ ?_
    congr 1
    apply NNReal.coe_injective
    simp
  have h2 : ∫⁻ x : ℝ, g ((s : ℝ) + x).toNNReal ∂(volume.restrict (Set.Ioc 0 (T : ℝ))) =
      ∫⁻ y : ℝ, g y.toNNReal ∂(volume.restrict (Set.Ioc (s : ℝ) ((s + T : ℝ≥0) : ℝ))) := by
    have hpre : (fun x : ℝ ↦ (s : ℝ) + x) ⁻¹' Set.Ioc (s : ℝ) ((s + T : ℝ≥0) : ℝ) =
        Set.Ioc (0 : ℝ) (T : ℝ) := by
      ext y; simp only [Set.mem_preimage, Set.mem_Ioc, NNReal.coe_add]
      constructor <;> intro ⟨hlo, hhi⟩ <;> constructor <;> linarith
    have hmap : (volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))).map (fun x : ℝ ↦ (s : ℝ) + x) =
        volume.restrict (Set.Ioc (s : ℝ) ((s + T : ℝ≥0) : ℝ)) := by
      have hmp := (measurePreserving_add_left (volume : Measure ℝ) (s : ℝ)).map_eq
      rw [← hpre, ← Measure.restrict_map (measurable_const_add (s : ℝ)) measurableSet_Ioc, hmp]
    rw [← hmap, lintegral_map (f := fun y : ℝ ↦ g y.toNNReal)
      (hg.comp measurable_real_toNNReal) (measurable_const_add (s : ℝ))]
  have h3 : ∫⁻ y : ℝ, g y.toNNReal ∂(volume.restrict (Set.Ioc (s : ℝ) ((s + T : ℝ≥0) : ℝ))) ≤
      ∫⁻ y : ℝ, g y.toNNReal ∂(volume.restrict (Set.Ioc (0 : ℝ) ((s + T : ℝ≥0) : ℝ))) := by
    refine lintegral_mono' (Measure.restrict_mono ?_ le_rfl) le_rfl
    intro y ⟨hy1, hy2⟩
    exact ⟨lt_of_le_of_lt s.coe_nonneg hy1, hy2⟩
  have h4 : ∫⁻ y : ℝ, g y.toNNReal ∂(volume.restrict (Set.Ioc (0 : ℝ) ((s + T : ℝ≥0) : ℝ))) =
      ∫⁻ u, g u ∂(timeMeasure (s + T)) := by
    rw [← map_coe_timeMeasure (s + T),
      NNReal.isClosedEmbedding_coe.measurableEmbedding.lintegral_map]
    refine lintegral_congr fun u ↦ ?_
    simp
  exact h1.trans_le (h2.trans_le (h3.trans_eq h4))

/-- Time-shifting a `BrownianIntegrable ℱ P` process yields a `BrownianIntegrable
(shiftedFiltration ℱ s) P` process. -/
theorem brownianIntegrable_shift {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (s : ℝ≥0) :
    BrownianIntegrable (shiftedFiltration ℱ s) P (fun r ω ↦ H (s + r) ω) := by
  refine ⟨isStronglyPredictable_shift hH.isStronglyPredictable s, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have hpred := isStronglyPredictable_shift hH.isStronglyPredictable s
  have hm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ H (s + p.1) p.2) ((timeMeasure T).prod P) :=
    (hpred.mono (shiftedFiltration ℱ s).predictable_le_prod).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr ⟨hm.pow 2, ?_⟩
  rw [HasFiniteIntegral,
    lintegral_prod (fun p ↦ ‖H (s + p.1) p.2 ^ 2‖ₑ) (hm.pow 2).eNorm]
  have h_prod : (∫⁻ r, ∫⁻ ω, ‖H (s + r) ω ^ 2‖ₑ ∂P ∂(timeMeasure T)) ≤
      ∫⁻ u, ∫⁻ ω, ‖H u ω ^ 2‖ₑ ∂P ∂(timeMeasure (s + T)) := by
    have hm_H : Measurable (Function.uncurry H) :=
      (hH.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable
    have hg_meas : Measurable (fun u : ℝ≥0 ↦ ∫⁻ ω, ‖H u ω ^ 2‖ₑ ∂P) :=
      Measurable.lintegral_prod_right' ((hm_H.pow_const 2).eNorm)
    exact lintegral_comp_add_left_timeMeasure_le s T hg_meas
  have h_fin := (hH.memLp_timeMeasure (s + T)).integrable_sq.2
  rw [HasFiniteIntegral] at h_fin
  change ∫⁻ p : ℝ≥0 × Ω, ‖H p.1 p.2 ^ 2‖ₑ ∂((timeMeasure (s + T)).prod P) < ∞ at h_fin
  rw [lintegral_prod (fun p ↦ ‖H p.1 p.2 ^ 2‖ₑ)
      ((hH.memLp_timeMeasure (s + T)).integrable_sq.aestronglyMeasurable.eNorm)] at h_fin
  exact h_prod.trans_lt h_fin

private lemma isStronglyPredictable_indicator_zero {ℱ : Filtration ℝ≥0 mΩ}
    {E : Set Ω} [DecidablePred (· ∈ E)] (hE : MeasurableSet[ℱ 0] E) {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyPredictable ℱ H) :
    IsStronglyPredictable ℱ (fun t ω ↦ if ω ∈ E then H t ω else 0) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hset : MeasurableSet[ℱ.predictable] {a : ℝ≥0 × Ω | a.2 ∈ E} := by
    have heq : {a : ℝ≥0 × Ω | a.2 ∈ E} =
        (({(0 : ℝ≥0)} : Set ℝ≥0) ×ˢ E) ∪ (Set.Ioi (0 : ℝ≥0) ×ˢ E) := by
      ext ⟨r, ω⟩
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod,
        Set.mem_singleton_iff, Set.mem_Ioi, pos_iff_ne_zero]
      tauto
    rw [heq]
    exact (MeasurableSpace.measurableSet_generateFrom <| Or.inl ⟨E, hE, rfl⟩).union
      (MeasurableSpace.measurableSet_generateFrom <| Or.inr ⟨0, E, hE, rfl⟩)
  exact hH.ite hset stronglyMeasurable_const

private lemma brownianIntegrable_indicator_zero {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {E : Set Ω} [DecidablePred (· ∈ E)] (hE : MeasurableSet[ℱ 0] E)
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    BrownianIntegrable ℱ P (fun t ω ↦ if ω ∈ E then H t ω else 0) := by
  refine ⟨isStronglyPredictable_indicator_zero hE hH.isStronglyPredictable, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have hm : AEStronglyMeasurable (Function.uncurry fun t ω ↦ if ω ∈ E then H t ω else 0)
      ((timeMeasure T).prod P) :=
    ((isStronglyPredictable_indicator_zero hE hH.isStronglyPredictable).mono
      ℱ.predictable_le_prod).aestronglyMeasurable
  refine (hH.memLp_timeMeasure T).mono hm (.of_forall fun p ↦ ?_)
  simp only [Function.uncurry]
  by_cases hp : p.2 ∈ E <;> simp [hp]

/-- Multiplying a `BrownianIntegrable` integrand by an `ℱ 0`-measurable event indicator commutes
with `itoIntegral` up to indistinguishability. -/
theorem itoIntegral_ite_mem_zero_indist {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {E : Set Ω} [DecidablePred (· ∈ E)] (hE : MeasurableSet[ℱ 0] E) {H : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) :
    hW.itoIntegral (fun t ω ↦ if ω ∈ E then H t ω else 0) ≡ᵐ[P]
      fun t ω ↦ if ω ∈ E then hW.itoIntegral H t ω else 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hHE := brownianIntegrable_indicator_zero hE hH
  have hcr : ∀ᵐ ω ∂P, Continuous (fun t ↦ if ω ∈ E then hW.itoIntegral H t ω else 0) := by
    filter_upwards [hW.ae_continuous_itoIntegral hc hH] with ω hω
    by_cases hωE : ω ∈ E
    · simpa [hωE] using hω
    · simpa [hωE] using (continuous_const : Continuous fun _ : ℝ≥0 ↦ (0 : ℝ))
  rw [indist_iff_forall_ae_eq (hW.ae_continuous_itoIntegral hc hHE) hcr]
  intro t
  obtain ⟨n, τ, a, C, -, hτ, ha, hb, herr⟩ := hH.exists_seq_simpleHolding_tendsto_eLpNorm
  have ha₂ : ∀ m j, j < n m → MemLp (a m j) 2 P := fun m j hj ↦
    MemLp.of_bound ((ha m j hj).mono (ℱ.le _)).aestronglyMeasurable (C m)
      (.of_forall fun ω ↦ hb m j hj ω)
  let aE (m j : ℕ) (ω : Ω) : ℝ := if ω ∈ E then a m j ω else 0
  have haE (m j : ℕ) (hj : j < n m) : StronglyMeasurable[ℱ (τ m j)] (aE m j) :=
    StronglyMeasurable.ite (ℱ.mono bot_le _ hE) (ha m j hj) stronglyMeasurable_const
  have haE_mΩ (m j : ℕ) (hj : j < n m) : StronglyMeasurable (aE m j) :=
    (haE m j hj).mono (ℱ.le _)
  have haE₂ (m j : ℕ) (hj : j < n m) : MemLp (aE m j) 2 P :=
    (ha₂ m j hj).mono (haE_mΩ m j hj).aestronglyMeasurable
      (.of_forall fun ω ↦ by by_cases hω : ω ∈ E <;> simp [aE, hω])
  have herrE : Tendsto (fun m ↦ eLpNorm
      (fun p ↦ simpleHolding (τ m) (n m) (aE m) p.1 p.2 -
        (if p.2 ∈ E then H p.1 p.2 else 0)) 2 ((timeMeasure t).prod P)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herr t) (fun _ ↦ zero_le)
      fun m ↦ by
      refine eLpNorm_mono_ae ?_ (.of_forall fun p ↦ ?_)
      · exact (((brownianIntegrable_simpleHolding (ℱ := ℱ) (haE m)
            (haE₂ m)).memLp_timeMeasure t).sub
          (hHE.memLp_timeMeasure t)).aestronglyMeasurable
      · have hsimp : simpleHolding (τ m) (n m) (aE m) p.1 p.2 =
            if p.2 ∈ E then simpleHolding (τ m) (n m) (a m) p.1 p.2 else 0 := by
          simp only [simpleHolding_def, aE]
          by_cases hpE : p.2 ∈ E <;> simp [hpE]
        rw [hsimp]
        by_cases hpE : p.2 ∈ E <;> simp [hpE]
  have hgains_eq (m : ℕ) (ω : Ω) :
      simpleGains (τ m) (n m) (aE m) W t ω =
        if ω ∈ E then simpleGains (τ m) (n m) (a m) W t ω else 0 := by
    simp only [simpleGains_def, aE]
    by_cases hωE : ω ∈ E <;> simp [hωE]
  have hind_eq : (fun ω ↦ if ω ∈ E then hW.itoIntegral H t ω else 0) =
      E.indicator (hW.itoIntegral H t) := by
    ext ω; by_cases hωE : ω ∈ E <;> simp [hωE]
  have hm_rhs_aem : AEStronglyMeasurable (fun ω ↦ if ω ∈ E then hW.itoIntegral H t ω else 0) P := by
    rw [hind_eq]
    exact (hW.memLp_itoIntegral hc hH t).aestronglyMeasurable.indicator (ℱ.le 0 _ hE)
  have htend_rhs : Tendsto (fun m ↦ eLpNorm
      (fun ω ↦ simpleGains (τ m) (n m) (aE m) W t ω -
        (if ω ∈ E then hW.itoIntegral H t ω else 0)) 2 P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((hW.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains t n τ a
        (fun m ↦ (hτ m).monotoneOn) ha ha₂ (herr t)) (fun _ ↦ zero_le) fun m ↦ ?_
    refine eLpNorm_mono_ae ?_ (.of_forall fun ω ↦ ?_)
    · have hm1 := (hW.memLp_simpleGains ((hτ m).monotoneOn) (haE m) (haE₂ m) t
        ).aestronglyMeasurable
      exact hm1.sub hm_rhs_aem
    · rw [hgains_eq m ω]
      by_cases hωE : ω ∈ E <;> simp [hωE]
  have hm_rhs : MemLp (fun ω ↦ if ω ∈ E then hW.itoIntegral H t ω else 0) 2 P :=
    (hW.memLp_itoIntegral hc hH t).mono hm_rhs_aem
      (.of_forall fun ω ↦ by by_cases hωE : ω ∈ E <;> simp [hωE])
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hW.memLp_simpleGains ((hτ m).monotoneOn) (haE m) (haE₂ m) t)
    (hW.memLp_itoIntegral hc hHE t) hm_rhs
    ((hW.isBrownianItoIntegral_itoIntegral hc hHE).tendsto_simpleGains t n τ aE
      (fun m ↦ (hτ m).monotoneOn) haE haE₂ herrE)
    htend_rhs

/-- Time-shift identity for the Brownian Itô integral:
`(hW.shift s).itoIntegral (fun r ω ↦ H (s + r) ω)` is indistinguishable from
`fun u ω ↦ hW.itoIntegral H (s + u) ω - hW.itoIntegral H s ω`. -/
theorem itoIntegral_shift_indist {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (s : ℝ≥0) :
    (hW.shift s).itoIntegral (fun r ω ↦ H (s + r) ω) ≡ᵐ[P]
      fun u ω ↦ hW.itoIntegral H (s + u) ω - hW.itoIntegral H s ω := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hc_s : ∀ᵐ ω ∂P, Continuous (fun u ↦ W (s + u) ω - W s ω) := by
    filter_upwards [hc] with ω hω
    exact (hω.comp (continuous_const.add continuous_id)).sub continuous_const
  have hHs := brownianIntegrable_shift hH s
  have hcr : ∀ᵐ ω ∂P, Continuous (fun u ↦ hW.itoIntegral H (s + u) ω - hW.itoIntegral H s ω) := by
    filter_upwards [hW.ae_continuous_itoIntegral hc hH] with ω hω
    exact (hω.comp (continuous_const.add continuous_id)).sub continuous_const
  rw [indist_iff_forall_ae_eq ((hW.shift s).ae_continuous_itoIntegral hc_s hHs) hcr]
  intro u
  let H_le : ℝ≥0 → Ω → ℝ := fun r ω ↦ if r ≤ s then H r ω else 0
  let H_tail : ℝ≥0 → Ω → ℝ := fun r ω ↦ if r ≤ s then 0 else H r ω
  have hH_le : BrownianIntegrable ℱ P H_le := hH.ite_le_const s
  have hH_tail_eq : H_tail = H - H_le := by
    ext r ω; by_cases hr : r ≤ s <;> simp [H_tail, H_le, hr]
  have hH_tail : BrownianIntegrable ℱ P H_tail := by
    rw [hH_tail_eq]; exact hH.sub hH_le
  have htail_ae : hW.itoIntegral H_tail (s + u) =ᵐ[P]
      fun ω ↦ hW.itoIntegral H (s + u) ω - hW.itoIntegral H s ω := by
    have h1 := (hW.itoIntegral_sub_indist hc hH hH_le).ae_eq_eval (s + u)
    have h2 := (hW.itoIntegral_indicator_Iic_indist hc hH s).ae_eq_eval (s + u)
    have hmin : min (s + u) s = s := min_eq_right le_self_add
    rw [hmin] at h2
    filter_upwards [h1, h2] with ω hω1 hω2
    have heq : hW.itoIntegral H_tail (s + u) ω = hW.itoIntegral (H - H_le) (s + u) ω := by
      rw [hH_tail_eq]
    rw [heq, hω1]
    simp only [Pi.sub_apply] at hω2 ⊢
    rw [hω2]
  obtain ⟨n, τ, a, C, -, hτ, ha, hb, herr⟩ := hHs.exists_seq_simpleHolding_tendsto_eLpNorm
  have ha_mΩ : ∀ m j, j < n m → StronglyMeasurable (a m j) := fun m j hj ↦
    (ha m j hj).mono ((shiftedFiltration ℱ s).le _)
  have ha₂ : ∀ m j, j < n m → MemLp (a m j) 2 P := fun m j hj ↦
    MemLp.of_bound (ha_mΩ m j hj).aestronglyMeasurable (C m)
      (.of_forall fun ω ↦ hb m j hj ω)
  let τ' (m j : ℕ) : ℝ≥0 := s + τ m j
  have hτ' (m : ℕ) : MonotoneOn (τ' m) (Set.Iic (n m)) :=
    fun i hi j hj hij ↦ add_le_add le_rfl ((hτ m).monotoneOn hi hj hij)
  have ha' (m j : ℕ) (hj : j < n m) : StronglyMeasurable[ℱ (τ' m j)] (a m j) := by
    have h := ha m j hj
    rwa [shiftedFiltration_apply] at h
  have hgains_eq (m : ℕ) :
      simpleGains (τ' m) (n m) (a m) W (s + u) =
        simpleGains (τ m) (n m) (a m) (fun t ω ↦ W (s + t) ω - W s ω) u := by
    ext ω
    simp only [simpleGains_def, τ']
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_min, ← add_min]
    ring
  have herr_tail : Tendsto (fun m ↦ eLpNorm
      (fun p ↦ simpleHolding (τ' m) (n m) (a m) p.1 p.2 - H_tail p.1 p.2) 2
        ((timeMeasure (s + u)).prod P)) atTop (𝓝 0) := by
    have hle (m : ℕ) : eLpNorm
        (fun p ↦ simpleHolding (τ' m) (n m) (a m) p.1 p.2 - H_tail p.1 p.2) 2
          ((timeMeasure (s + u)).prod P) ≤
        eLpNorm (fun p ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H (s + p.1) p.2) 2
          ((timeMeasure u).prod P) := by
      have hm_lhs : AEStronglyMeasurable
          (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ' m) (n m) (a m) p.1 p.2 - H_tail p.1 p.2)
          ((timeMeasure (s + u)).prod P) :=
        (((brownianIntegrable_simpleHolding (ℱ := ℱ) (ha' m) (ha₂ m)).memLp_timeMeasure
          (s + u)).sub (hH_tail.memLp_timeMeasure (s + u))).aestronglyMeasurable
      have hm_rhs : AEStronglyMeasurable
          (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - H (s + p.1) p.2)
          ((timeMeasure u).prod P) :=
        (((brownianIntegrable_simpleHolding (ℱ := shiftedFiltration ℱ s) (ha m)
          (ha₂ m)).memLp_timeMeasure u).sub (hHs.memLp_timeMeasure u)).aestronglyMeasurable
      have hsub (m : ℕ) (r : ℝ≥0) (ω : Ω) :
          simpleHolding (τ' m) (n m) (a m) (s + r) ω =
            simpleHolding (τ m) (n m) (a m) r ω := by
        simp only [simpleHolding_def, τ']
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmem : s + r ∈ Set.Ioc (s + τ m j) (s + τ m (j + 1)) ↔
            r ∈ Set.Ioc (τ m j) (τ m (j + 1)) := by
          simp [Set.mem_Ioc]
        by_cases h : r ∈ Set.Ioc (τ m j) (τ m (j + 1))
        · simp [h, hmem.mpr h]
        · simp [h, show s + r ∉ Set.Ioc (s + τ m j) (s + τ m (j + 1)) from fun hh ↦ h (hmem.mp hh)]
      have hzero (m : ℕ) {r : ℝ≥0} (hr : r ≤ s) (ω : Ω) :
          simpleHolding (τ' m) (n m) (a m) r ω - H_tail r ω = 0 := by
        have hs0 : simpleHolding (τ' m) (n m) (a m) r ω = 0 := by
          simp only [simpleHolding_def, τ']
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hnot : r ∉ Set.Ioc (s + τ m j) (s + τ m (j + 1)) := by
            intro ⟨hlo, _⟩; exact absurd (hlo.trans_le hr) (not_lt.mpr le_self_add)
          simp [hnot]
        simp [hs0, H_tail, hr]
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hm_lhs,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hm_rhs,
        ENNReal.toReal_ofNat]
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [lintegral_prod _ (hm_lhs.eNorm.pow_const 2),
        lintegral_prod _ (hm_rhs.eNorm.pow_const 2)]
      dsimp only
      have hinner (r : ℝ≥0) :
          (∫⁻ ω, ‖simpleHolding (τ' m) (n m) (a m) (s + r) ω - H_tail (s + r) ω‖ₑ ^ (2 : ℝ) ∂P) ≤
          ∫⁻ ω, ‖simpleHolding (τ m) (n m) (a m) r ω - H (s + r) ω‖ₑ ^ (2 : ℝ) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        rw [hsub m r ω]
        by_cases hr0 : r = 0
        · subst hr0
          have h0 : simpleHolding (τ m) (n m) (a m) 0 ω = 0 := by
            simp only [simpleHolding_def]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hnot : (0 : ℝ≥0) ∉ Set.Ioc (τ m j) (τ m (j + 1)) := by
              intro ⟨hlo, _⟩; exact not_lt_of_ge (zero_le : 0 ≤ τ m j) hlo
            simp [hnot]
          simp [h0, H_tail]
        · have hnot : ¬ (s + r ≤ s) := by
            intro hle; exact hr0 (nonpos_iff_eq_zero.mp (by simpa using hle))
          simp [H_tail, hnot]
      calc ∫⁻ r, ∫⁻ ω, ‖simpleHolding (τ' m) (n m) (a m) r ω - H_tail r ω‖ₑ ^ (2 : ℝ) ∂P
              ∂(timeMeasure (s + u))
          = ∫⁻ x : ℝ, ∫⁻ ω, ‖simpleHolding (τ' m) (n m) (a m) x.toNNReal ω -
                H_tail x.toNNReal ω‖ₑ ^ (2 : ℝ) ∂P
              ∂(volume.restrict (Set.Ioc 0 ((s + u : ℝ≥0) : ℝ))) := by
            rw [← map_coe_timeMeasure (s + u),
              NNReal.isClosedEmbedding_coe.measurableEmbedding.lintegral_map]
            refine lintegral_congr fun r ↦ ?_; simp
        _ = ∫⁻ x : ℝ, ∫⁻ ω, ‖simpleHolding (τ' m) (n m) (a m) x.toNNReal ω -
                H_tail x.toNNReal ω‖ₑ ^ (2 : ℝ) ∂P
              ∂(volume.restrict (Set.Ioc (s : ℝ) ((s + u : ℝ≥0) : ℝ))) := by
            have hsplit : Set.Ioc (0 : ℝ) ((s + u : ℝ≥0) : ℝ) =
                Set.Ioc 0 (s : ℝ) ∪ Set.Ioc (s : ℝ) ((s + u : ℝ≥0) : ℝ) := by
              ext x; simp only [Set.mem_Ioc, Set.mem_union, NNReal.coe_add]
              constructor
              · intro ⟨h0, hu⟩
                by_cases hxs : x ≤ s
                · exact Or.inl ⟨h0, hxs⟩
                · exact Or.inr ⟨lt_of_not_ge hxs, hu⟩
              · rintro (⟨h0, hxs⟩ | ⟨hxs, hu⟩)
                · exact ⟨h0, hxs.trans (by linarith [u.coe_nonneg])⟩
                · exact ⟨lt_of_le_of_lt s.coe_nonneg hxs, hu⟩
            rw [hsplit,
              Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
              lintegral_add_measure]
            have hzero_int : ∫⁻ x : ℝ, ∫⁻ ω, ‖simpleHolding (τ' m) (n m) (a m) x.toNNReal ω -
                H_tail x.toNNReal ω‖ₑ ^ (2 : ℝ) ∂P ∂(volume.restrict (Set.Ioc 0 (s : ℝ))) = 0 := by
              refine lintegral_eq_zero_of_ae_eq_zero ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
              have hx_nn : x.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.mpr hx.2
              simp [hzero m hx_nn]
            rw [hzero_int, zero_add]
        _ = ∫⁻ y : ℝ, ∫⁻ ω, ‖simpleHolding (τ' m) (n m) (a m) (s + y.toNNReal) ω -
                H_tail (s + y.toNNReal) ω‖ₑ ^ (2 : ℝ) ∂P
              ∂(volume.restrict (Set.Ioc 0 (u : ℝ))) := by
            have hpre : (fun y : ℝ ↦ (s : ℝ) + y) ⁻¹' Set.Ioc (s : ℝ) ((s + u : ℝ≥0) : ℝ) =
                Set.Ioc (0 : ℝ) (u : ℝ) := by
              ext y; simp only [Set.mem_preimage, Set.mem_Ioc, NNReal.coe_add]
              constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
            have hmap : (volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).map (fun y : ℝ ↦ (s : ℝ) + y) =
                volume.restrict (Set.Ioc (s : ℝ) ((s + u : ℝ≥0) : ℝ)) := by
              have hmp := (measurePreserving_add_left (volume : Measure ℝ) (s : ℝ)).map_eq
              rw [← hpre, ← Measure.restrict_map (measurable_const_add (s : ℝ)) measurableSet_Ioc,
                hmp]
            rw [← hmap, lintegral_map]
            · refine lintegral_congr_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
              congr 1; ext ω; congr 1
              have hcoe : ((s : ℝ) + y).toNNReal = s + y.toNNReal := by
                apply NNReal.coe_injective
                simp [Real.coe_toNNReal _ (add_nonneg s.coe_nonneg hy.1.le),
                  Real.coe_toNNReal _ hy.1.le]
              rw [hcoe]
            · refine Measurable.lintegral_prod_right' (f := fun p : ℝ × Ω ↦
                  ‖simpleHolding (τ' m) (n m) (a m) p.1.toNNReal p.2 -
                    H_tail p.1.toNNReal p.2‖ₑ ^ (2 : ℝ)) ?_
              have hm_p : Measurable (fun p : ℝ≥0 × Ω ↦
                  simpleHolding (τ' m) (n m) (a m) p.1 p.2 - H_tail p.1 p.2) :=
                ((((brownianIntegrable_simpleHolding (ℱ := ℱ) (ha' m) (ha₂ m)).sub
                  hH_tail).isStronglyPredictable).mono ℱ.predictable_le_prod).measurable
              exact ((hm_p.comp (measurable_real_toNNReal.prodMap measurable_id)).eNorm).pow_const _
            · exact measurable_const_add _
        _ ≤ ∫⁻ y : ℝ, ∫⁻ ω, ‖simpleHolding (τ m) (n m) (a m) y.toNNReal ω -
                H (s + y.toNNReal) ω‖ₑ ^ (2 : ℝ) ∂P
              ∂(volume.restrict (Set.Ioc 0 (u : ℝ))) :=
            lintegral_mono fun y ↦ hinner y.toNNReal
        _ = ∫⁻ r, ∫⁻ ω, ‖simpleHolding (τ m) (n m) (a m) r ω - H (s + r) ω‖ₑ ^ (2 : ℝ) ∂P
              ∂(timeMeasure u) := by
            rw [← map_coe_timeMeasure u,
              NNReal.isClosedEmbedding_coe.measurableEmbedding.lintegral_map]
            refine lintegral_congr fun r ↦ ?_; simp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herr u)
      (fun _ ↦ zero_le) hle
  have heq_sub : (hW.shift s).itoIntegral (fun r ω ↦ H (s + r) ω) u =ᵐ[P]
      hW.itoIntegral H_tail (s + u) :=
    ae_eq_of_tendsto_eLpNorm_two
      (fun m ↦ (hW.shift s).memLp_simpleGains ((hτ m).monotoneOn) (ha m) (ha₂ m) u)
      ((hW.shift s).memLp_itoIntegral hc_s hHs u)
      (hW.memLp_itoIntegral hc hH_tail (s + u))
      ((hW.shift s).isBrownianItoIntegral_itoIntegral hc_s hHs |>.tendsto_simpleGains u n τ a
        (fun m ↦ (hτ m).monotoneOn) ha ha₂ (herr u))
      (by
        simp_rw [← hgains_eq]
        exact (hW.isBrownianItoIntegral_itoIntegral hc hH_tail).tendsto_simpleGains (s + u) n τ' a
          hτ' ha' ha₂ herr_tail)
  exact heq_sub.trans htail_ae

/-- Changing to a finer filtration preserves `BrownianIntegrable` and `itoIntegral` up to
indistinguishability. -/
theorem itoIntegral_mono_filtration_indist {ℱ₁ ℱ₂ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hle : ∀ t : ℝ≥0, ℱ₁ t ≤ ℱ₂ t)
    (hW₁ : IsFilteredPreBrownianReal ℱ₁ W P) (hW₂ : IsFilteredPreBrownianReal ℱ₂ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ₁ P H) :
    BrownianIntegrable ℱ₂ P H ∧ hW₁.itoIntegral H ≡ᵐ[P] hW₂.itoIntegral H := by
  have := (hW₁.hasLaw_eval 0).isProbabilityMeasure
  have hpred_le : ℱ₁.predictable ≤ ℱ₂.predictable := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ₂.predictable
    refine MeasurableSpace.generateFrom_le fun t ht ↦ ?_
    rcases ht with ⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩
    · exact MeasurableSpace.measurableSet_generateFrom <| Or.inl ⟨A, hle 0 _ hA, rfl⟩
    · exact MeasurableSpace.measurableSet_generateFrom <| Or.inr ⟨i, A, hle i _ hA, rfl⟩
  have hH₂ : BrownianIntegrable ℱ₂ P H :=
    ⟨hH.isStronglyPredictable.mono hpred_le, hH.memLp⟩
  refine ⟨hH₂, ?_⟩
  rw [indist_iff_forall_ae_eq (hW₁.ae_continuous_itoIntegral hc hH)
    (hW₂.ae_continuous_itoIntegral hc hH₂)]
  intro t
  obtain ⟨n, τ, a, C, -, hτ, ha, hb, herr⟩ := hH.exists_seq_simpleHolding_tendsto_eLpNorm
  have ha_mΩ : ∀ m j, j < n m → StronglyMeasurable (a m j) := fun m j hj ↦
    (ha m j hj).mono (ℱ₁.le _)
  have ha₂ : ∀ m j, j < n m → MemLp (a m j) 2 P := fun m j hj ↦
    MemLp.of_bound (ha_mΩ m j hj).aestronglyMeasurable (C m)
      (.of_forall fun ω ↦ hb m j hj ω)
  have ha' : ∀ m j, j < n m → StronglyMeasurable[ℱ₂ (τ m j)] (a m j) := fun m j hj ↦
    (ha m j hj).mono (hle (τ m j))
  exact ae_eq_of_tendsto_eLpNorm_two
    (fun m ↦ hW₁.memLp_simpleGains ((hτ m).monotoneOn) (ha m) (ha₂ m) t)
    (hW₁.memLp_itoIntegral hc hH t)
    (hW₂.memLp_itoIntegral hc hH₂ t)
    ((hW₁.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains t n τ a
      (fun m ↦ (hτ m).monotoneOn) ha ha₂ (herr t))
    ((hW₂.isBrownianItoIntegral_itoIntegral hc hH₂).tendsto_simpleGains t n τ a
      (fun m ↦ (hτ m).monotoneOn) ha' ha₂ (herr t))

end ShiftedIto

/-! ### 2. Shifted SDE Solutions and `L²` Stability on Initial Events -/

section ShiftedSDEAndStability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N M : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
  {hW : ∀ m : Fin M, IsFilteredPreBrownianReal ℱ (W m) P}

/-- Shifting an `IsSDESolution` by `s : ℝ≥0` produces an `IsSDESolution` with respect to
`shiftedFiltration ℱ s` and the shifted Brownian motions `W m (s + ·) - W m s`, starting at
`X s`. -/
theorem isSDESolution_shift [IsProbabilityMeasure P]
    {b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ)}
    {σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ}
    {X₀ : Ω → Fin N → ℝ} {X : ℝ≥0 → Ω → Fin N → ℝ}
    (hW_cont : ∀ m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hX : IsSDESolution ℱ W P hW b σ X₀ X) (s : ℝ≥0) :
    IsSDESolution (shiftedFiltration ℱ s)
      (fun m u ω ↦ W m (s + u) ω - W m s ω) P (fun m ↦ (hW m).shift s)
      (fun u y ↦ b (s + u) y) (fun u y ↦ σ (s + u) y)
      (X s) (fun u ω ↦ X (s + u) ω) := by
  refine isSDESolution_iff.mpr fun i ↦ ?_
  have hXi := hX.isMultiItoProcess i
  refine isMultiItoProcess_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun u ↦ ?_⟩
  · exact (hXi.isStronglyPredictable_X.stronglyAdapted s).mono
      (by rw [shiftedFiltration_apply, add_zero])
  · exact hXi.memLp_X s
  · exact isStronglyPredictable_shift hXi.isStronglyPredictable_X s
  · filter_upwards [hXi.ae_continuous_X] with ω hω
    exact hω.comp (continuous_const.add continuous_id)
  · exact fun u ↦ hXi.memLp_X (s + u)
  · exact brownianIntegrable_shift hXi.brownianIntegrable_drift s
  · exact fun m ↦ brownianIntegrable_shift (hXi.brownianIntegrable_diff m) s
  · have h_int_split : ∀ᵐ ω ∂P,
        (∫ r in Set.Ioc 0 (s + u), b r (X r ω) i ∂nnvolume) -
          (∫ r in Set.Ioc 0 s, b r (X r ω) i ∂nnvolume) =
          ∫ r in Set.Ioc 0 u, b (s + r) (X (s + r) ω) i ∂nnvolume := by
      filter_upwards [ae_integrableOn_and_continuous_Ioc hXi.brownianIntegrable_drift] with ω hω
      have hint_su : IntegrableOn (fun r ↦ b r (X r ω) i) (Set.Ioc 0 (s + u)) nnvolume :=
        hω.1 (s + u)
      have hint_s : IntegrableOn (fun r ↦ b r (X r ω) i) (Set.Ioc 0 s) nnvolume := hω.1 s
      have hint_su_sub : IntegrableOn (fun r ↦ b r (X r ω) i) (Set.Ioc s (s + u)) nnvolume :=
        hint_su.mono_set (Set.Ioc_subset_Ioc_left (zero_le : 0 ≤ s))
      have hunion : Set.Ioc 0 (s + u) = Set.Ioc 0 s ∪ Set.Ioc s (s + u) := by
        ext r; simp only [Set.mem_Ioc, Set.mem_union]
        constructor
        · intro ⟨h0, hsu⟩
          by_cases hrs : r ≤ s
          · exact Or.inl ⟨h0, hrs⟩
          · exact Or.inr ⟨lt_of_not_ge hrs, hsu⟩
        · rintro (⟨h0, hrs⟩ | ⟨hrs, hsu⟩)
          · exact ⟨h0, hrs.trans le_self_add⟩
          · exact ⟨lt_of_le_of_lt (zero_le : 0 ≤ s) hrs, hsu⟩
      have hdisj : Disjoint (Set.Ioc 0 s) (Set.Ioc s (s + u)) := Set.Ioc_disjoint_Ioc_of_le le_rfl
      have hadd := setIntegral_union hdisj measurableSet_Ioc hint_s hint_su_sub
      rw [← hunion] at hadd
      have htrans : ∫ r in Set.Ioc s (s + u), b r (X r ω) i ∂nnvolume =
          ∫ r in Set.Ioc 0 u, b (s + r) (X (s + r) ω) i ∂nnvolume := by
        have hcoe1 : ∫ r in Set.Ioc s (s + u), b r (X r ω) i ∂nnvolume =
            ∫ x in (s : ℝ)..((s + u : ℝ≥0) : ℝ), b x.toNNReal (X x.toNNReal ω) i := by
          rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr le_self_add),
            ← map_coe_nnvolume_Ioc s (s + u)]
          have hmeas_em := NNReal.isClosedEmbedding_coe.measurableEmbedding
          rw [hmeas_em.integral_map]
          simp only [Real.toNNReal_coe]
        have hcoe2 : ∫ r in Set.Ioc 0 u, b (s + r) (X (s + r) ω) i ∂nnvolume =
            ∫ x in (0 : ℝ)..(u : ℝ),
              b ((s : ℝ) + x).toNNReal (X ((s : ℝ) + x).toNNReal ω) i := by
          rw [intervalIntegral.integral_of_le u.coe_nonneg,
            show Set.Ioc (0 : ℝ) (u : ℝ) = Set.Ioc ((0 : ℝ≥0) : ℝ) (u : ℝ) from rfl,
            ← map_coe_nnvolume_Ioc 0 u]
          have hmeas_em := NNReal.isClosedEmbedding_coe.measurableEmbedding
          rw [hmeas_em.integral_map]
          refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
          have hcoe : ((s : ℝ) + (r : ℝ)).toNNReal = s + r := by
            apply NNReal.coe_injective; simp
          rw [hcoe]
        rw [hcoe1, hcoe2, NNReal.coe_add, intervalIntegral.integral_comp_add_left
          (fun x ↦ b x.toNNReal (X x.toNNReal ω) i), add_zero]
      linarith
    have h_ito_split : ∀ᵐ ω ∂P,
        (∑ m : Fin M, (hW m).itoIntegral (fun r ω' ↦ σ r (X r ω') i m) (s + u) ω) -
          (∑ m : Fin M, (hW m).itoIntegral (fun r ω' ↦ σ r (X r ω') i m) s ω) =
          ∑ m : Fin M, ((hW m).shift s).itoIntegral
            (fun r ω' ↦ σ (s + r) (X (s + r) ω') i m) u ω := by
      filter_upwards [ae_all_iff.mpr fun m : Fin M ↦
        (itoIntegral_shift_indist (hW m) (hW_cont m)
          (hXi.brownianIntegrable_diff m) s).ae_eq_eval u] with ω hω
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ (hω m).symm
    filter_upwards [hXi.ae_eq (s + u), hXi.ae_eq s, h_int_split, h_ito_split] with ω hsu hs hi hito
    have heq_drift :
        ∫ r in Set.Ioc 0 (s + u), b r (X r ω) i ∂nnvolume =
          (∫ r in Set.Ioc 0 s, b r (X r ω) i ∂nnvolume) +
            ∫ r in Set.Ioc 0 u, b (s + r) (X (s + r) ω) i ∂nnvolume :=
      eq_add_of_sub_eq' hi
    have heq_ito :
        ∑ m : Fin M, (hW m).itoIntegral (fun r ω' ↦ σ r (X r ω') i m) (s + u) ω =
          (∑ m : Fin M, (hW m).itoIntegral (fun r ω' ↦ σ r (X r ω') i m) s ω) +
            ∑ m : Fin M, ((hW m).shift s).itoIntegral
              (fun r ω' ↦ σ (s + r) (X (s + r) ω') i m) u ω :=
      eq_add_of_sub_eq' hito
    rw [hsu, hs, heq_drift, heq_ito]
    ac_rfl

/-- Quantitative `L²` Grönwall stability on any `ℱ 0`-measurable event `E` for two strong `L²`
solutions `X` and `Y` of the same Lipschitz SDE with possibly different initial values `X₀, Y₀`. -/
theorem sde_L2_sub_le_on_event [IsProbabilityMeasure P]
    {b : ℝ≥0 → (Fin N → ℝ) → (Fin N → ℝ)}
    {σ : ℝ≥0 → (Fin N → ℝ) → Matrix (Fin N) (Fin M) ℝ}
    {X₀ Y₀ : Ω → Fin N → ℝ} {X Y : ℝ≥0 → Ω → Fin N → ℝ} {D : ℝ}
    (hW_cont : ∀ m, ∀ᵐ ω ∂P, Continuous (fun t ↦ W m t ω))
    (hlip : HasSDELipschitz b σ D)
    (hX : IsSDESolution ℱ W P hW b σ X₀ X)
    (hY : IsSDESolution ℱ W P hW b σ Y₀ Y)
    {E : Set Ω} (hE : MeasurableSet[ℱ 0] E) (t : ℝ≥0) :
    ∑ i : Fin N, ∫ ω in E, (X t ω i - Y t ω i) ^ 2 ∂P ≤
      3 * (∑ i : Fin N, ∫ ω in E, (X₀ ω i - Y₀ ω i) ^ 2 ∂P) *
        Real.exp (3 * ((t : ℝ) + (M : ℝ)) * D ^ 2 * (t : ℝ)) := by
  classical
  let Z : ℝ≥0 → Ω → Fin N → ℝ := fun u ω i ↦ if ω ∈ E then X u ω i - Y u ω i else 0
  let Z₀ : Ω → Fin N → ℝ := fun ω i ↦ if ω ∈ E then X₀ ω i - Y₀ ω i else 0
  have hE_mΩ : MeasurableSet E := ℱ.le 0 _ hE
  have hZ (i : Fin N) : IsMultiItoProcess ℱ W P hW
      (fun u ω ↦ Z u ω i) (fun ω ↦ Z₀ ω i)
      (fun r ω ↦ if ω ∈ E then b r (X r ω) i - b r (Y r ω) i else 0)
      (fun m r ω ↦ if ω ∈ E then σ r (X r ω) i m - σ r (Y r ω) i m else 0) := by
    have hXi := hX.isMultiItoProcess i
    have hYi := hY.isMultiItoProcess i
    have hXY₀_sm : StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i - Y₀ ω i) :=
      hXi.stronglyMeasurable_init.sub hYi.stronglyMeasurable_init
    have hZ₀_sm : StronglyMeasurable[ℱ 0] (fun ω ↦ Z₀ ω i) :=
      StronglyMeasurable.ite hE hXY₀_sm stronglyMeasurable_const
    have hZ₀_lp : MemLp (fun ω ↦ Z₀ ω i) 2 P :=
      (hXi.memLp_init.sub hYi.memLp_init).mono (hZ₀_sm.mono (ℱ.le 0)).aestronglyMeasurable
        (.of_forall fun ω ↦ by by_cases hω : ω ∈ E <;> simp [Z₀, hω])
    have hXY_pred : IsStronglyPredictable ℱ (fun u ω ↦ X u ω i - Y u ω i) :=
      hXi.isStronglyPredictable_X.sub hYi.isStronglyPredictable_X
    have hZ_pred : IsStronglyPredictable ℱ (fun u ω ↦ Z u ω i) :=
      isStronglyPredictable_indicator_zero hE hXY_pred
    have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ Z u ω i) := by
      filter_upwards [hXi.ae_continuous_X, hYi.ae_continuous_X] with ω hx hy
      by_cases hω : ω ∈ E
      · convert hx.sub hy using 1; ext u; simp [Z, hω]
      · simpa [Z, hω] using (continuous_const : Continuous fun _ : ℝ≥0 ↦ (0 : ℝ))
    have hZ_lp (u : ℝ≥0) : MemLp (fun ω ↦ Z u ω i) 2 P :=
      ((hXi.memLp_X u).sub (hYi.memLp_X u)).mono
        ((hZ_pred.stronglyAdapted u).mono (ℱ.le u)).aestronglyMeasurable
        (.of_forall fun ω ↦ by by_cases hω : ω ∈ E <;> simp [Z, hω])
    have hZ_drift : BrownianIntegrable ℱ P
        (fun r ω ↦ if ω ∈ E then b r (X r ω) i - b r (Y r ω) i else 0) :=
      brownianIntegrable_indicator_zero hE
        (hXi.brownianIntegrable_drift.sub hYi.brownianIntegrable_drift)
    have hZ_diff (m : Fin M) : BrownianIntegrable ℱ P
        (fun r ω ↦ if ω ∈ E then σ r (X r ω) i m - σ r (Y r ω) i m else 0) :=
      brownianIntegrable_indicator_zero hE
        ((hXi.brownianIntegrable_diff m).sub (hYi.brownianIntegrable_diff m))
    refine isMultiItoProcess_iff.mpr
      ⟨hZ₀_sm, hZ₀_lp, hZ_pred, hZ_cont, hZ_lp, hZ_drift, hZ_diff, fun u ↦ ?_⟩
    filter_upwards [hXi.ae_eq u, hYi.ae_eq u,
      ae_integrableOn_and_continuous_Ioc hXi.brownianIntegrable_drift,
      ae_integrableOn_and_continuous_Ioc hYi.brownianIntegrable_drift,
      ae_all_iff.mpr fun m : Fin M ↦ (itoIntegral_ite_mem_zero_indist (hW m) (hW_cont m) hE
        ((hXi.brownianIntegrable_diff m).sub (hYi.brownianIntegrable_diff m))).ae_eq_eval u,
      ae_all_iff.mpr fun m : Fin M ↦ ((hW m).itoIntegral_sub_indist (hW_cont m)
        (hXi.brownianIntegrable_diff m) (hYi.brownianIntegrable_diff m)).ae_eq_eval u]
      with ω hx hy hax hay hEito hsub_ito
    by_cases hω : ω ∈ E
    · have hito_eq : (∑ m : Fin M, (hW m).itoIntegral
          (fun r ω' ↦ if ω' ∈ E then σ r (X r ω') i m - σ r (Y r ω') i m else 0) u ω) =
          (∑ m : Fin M, (hW m).itoIntegral (fun r ω' ↦ σ r (X r ω') i m) u ω) -
            (∑ m : Fin M, (hW m).itoIntegral (fun r ω' ↦ σ r (Y r ω') i m) u ω) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have h1 : (hW m).itoIntegral
            (fun r ω' ↦ if ω' ∈ E then σ r (X r ω') i m - σ r (Y r ω') i m else 0) u ω =
            (hW m).itoIntegral
              ((fun s ω' ↦ σ s (X s ω') i m) - fun s ω' ↦ σ s (Y s ω') i m) u ω := by
          simpa [hω, Pi.sub_apply] using hEito m
        rw [h1]
        exact hsub_ito m
      simp only [Z, Z₀, hω, ↓reduceIte, hx, hy, hito_eq, integral_sub (hax.1 u) (hay.1 u)]
      ring
    · have hito_eq : (∑ m : Fin M, (hW m).itoIntegral
          (fun r ω' ↦ if ω' ∈ E then σ r (X r ω') i m - σ r (Y r ω') i m else 0) u ω) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        simpa [hω, Pi.sub_apply] using hEito m
      simp [Z, Z₀, hω, hito_eq]
  let T : ℝ≥0 := t
  let φ (r : ℝ) : ℝ := ∑ j : Fin N, ∫ ω, (Z r.toNNReal ω j) ^ 2 ∂P
  let φ₀ : ℝ := ∑ j : Fin N, ∫ ω, (Z₀ ω j) ^ 2 ∂P
  let K : ℝ := 3 * ((T : ℝ) + (M : ℝ)) * D ^ 2
  have hK_nn : 0 ≤ K := by positivity
  have hcoord_cont (j : Fin N) :
      ContinuousOn (fun r : ℝ ↦ ∫ ω, (Z r.toNNReal ω j) ^ 2 ∂P) (Set.Icc 0 (T : ℝ)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let S (ω : Ω) : ℝ := sSup ((fun s ↦ |Z s ω j|) '' Set.Icc 0 T)
    refine continuous_of_dominated (bound := fun ω ↦ (S ω) ^ 2)
      (fun r ↦ ((hZ j).memLp_X r.1.toNNReal).integrable_sq.aestronglyMeasurable)
      (fun r ↦ ?_) ((hZ j).memLp_sSup_abs_Icc hW_cont T).integrable_sq ?_
    · filter_upwards [(hZ j).ae_continuous_X] with ω hω
      have hr_le : r.1.toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ r.2.1]; exact r.2.2
      have hle : |Z r.1.toNNReal ω j| ≤ S ω :=
        le_csSup (isCompact_Icc.image hω.abs).bddAbove
          ⟨r.1.toNNReal, ⟨(zero_le : 0 ≤ r.1.toNNReal), hr_le⟩, rfl⟩
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (Z r.1.toNNReal ω j)]
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    · filter_upwards [(hZ j).ae_continuous_X] with ω hω
      exact (hω.comp (continuous_real_toNNReal.comp continuous_subtype_val)).pow 2
  have hφ_cont : ContinuousOn φ (Set.Icc 0 (T : ℝ)) := by
    have hsum_cont (s : Finset (Fin N)) :
        ContinuousOn (fun r : ℝ ↦ ∑ j ∈ s, ∫ ω, (Z r.toNNReal ω j) ^ 2 ∂P)
          (Set.Icc 0 (T : ℝ)) := by
      induction s using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert j s _ ih =>
        simp_rw [Finset.sum_insert ‹j ∉ s›]
        exact (hcoord_cont j).add ih
    exact hsum_cont Finset.univ
  have hφ_ineq : ∀ r ∈ Set.Icc (0 : ℝ) (T : ℝ), φ r ≤ 3 * φ₀ + K * ∫ u in (0 : ℝ)..r, φ u := by
    intro r hr
    let s : ℝ≥0 := r.toNNReal
    have hs_coe : (s : ℝ) = r := Real.coe_toNNReal r hr.1
    have hsT : s ≤ T := by rw [← NNReal.coe_le_coe, hs_coe]; exact hr.2
    let μs : Measure (ℝ≥0 × Ω) := (timeMeasure s).prod P
    let aZ (j : Fin N) (p : ℝ≥0 × Ω) : ℝ :=
      if p.2 ∈ E then b p.1 (X p.1 p.2) j - b p.1 (Y p.1 p.2) j else 0
    let bZ (j : Fin N) (m : Fin M) (p : ℝ≥0 × Ω) : ℝ :=
      if p.2 ∈ E then σ p.1 (X p.1 p.2) j m - σ p.1 (Y p.1 p.2) j m else 0
    have hcoord (j : Fin N) :
        ∫ ω, (Z s ω j) ^ 2 ∂P ≤
          3 * (∫ ω, (Z₀ ω j) ^ 2 ∂P) +
          3 * (T : ℝ) * (∫ p, (aZ j p) ^ 2 ∂μs) +
          3 * (M : ℝ) * ∑ m : Fin M, ∫ p, (bZ j m p) ^ 2 ∂μs := by
      have hstep := (hZ j).integral_sq_le_of_le hW_cont (T := s) le_rfl
      rw [Fintype.card_fin] at hstep
      have hs_le : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hsT
      have ha_nn : 0 ≤ ∫ p, (aZ j p) ^ 2 ∂μs := integral_nonneg fun _ ↦ sq_nonneg _
      nlinarith
    have ha_int (j : Fin N) : Integrable (fun p : ℝ≥0 × Ω ↦ (aZ j p) ^ 2) μs :=
      ((hZ j).brownianIntegrable_drift.memLp_timeMeasure s).integrable_sq
    have hb_int (j : Fin N) (m : Fin M) : Integrable (fun p : ℝ≥0 × Ω ↦ (bZ j m p) ^ 2) μs :=
      (((hZ j).brownianIntegrable_diff m).memLp_timeMeasure s).integrable_sq
    have hZ_int (j : Fin N) : Integrable (fun p : ℝ≥0 × Ω ↦ (Z p.1 p.2 j) ^ 2) μs :=
      ((hZ j).memLp_timeMeasure hW_cont s).integrable_sq
    have hsum_b_int : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ j : Fin N, (aZ j p) ^ 2) μs :=
      integrable_finsetSum Finset.univ fun j _ ↦ ha_int j
    have hsum_σ_int : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ j : Fin N, ∑ m : Fin M, (bZ j m p) ^ 2) μs :=
      integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun m _ ↦ hb_int j m
    have hsum_Z_int : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ j : Fin N, (Z p.1 p.2 j) ^ 2) μs :=
      integrable_finsetSum Finset.univ fun j _ ↦ hZ_int j
    have hstep_prod :
        φ r ≤ 3 * φ₀ + 3 * ((T : ℝ) + (M : ℝ)) *
          ∫ p : ℝ≥0 × Ω,
            ((∑ j : Fin N, (aZ j p) ^ 2) + ∑ j : Fin N, ∑ m : Fin M, (bZ j m p) ^ 2) ∂μs := by
      have ha_nn : 0 ≤ ∫ p, (∑ j : Fin N, (aZ j p) ^ 2) ∂μs :=
        integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hb_nn : 0 ≤ ∫ p, (∑ j : Fin N, ∑ m : Fin M, (bZ j m p) ^ 2) ∂μs :=
        integral_nonneg fun _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h1 : φ r ≤
          3 * φ₀ +
          3 * (T : ℝ) * (∫ p, (∑ j : Fin N, (aZ j p) ^ 2) ∂μs) +
          3 * (M : ℝ) * (∫ p, (∑ j : Fin N, ∑ m : Fin M, (bZ j m p) ^ 2) ∂μs) := by
        rw [integral_finsetSum Finset.univ fun j _ ↦ ha_int j,
          integral_finsetSum Finset.univ fun j _ ↦
            integrable_finsetSum Finset.univ fun m _ ↦ hb_int j m]
        simp_rw [integral_finsetSum Finset.univ fun m _ ↦ hb_int _ m]
        dsimp only [φ, φ₀]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ ↦ hcoord j
      rw [integral_add hsum_b_int hsum_σ_int]
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
      nlinarith [T.coe_nonneg]
    have hlip_prod :
        ∫ p : ℝ≥0 × Ω,
          ((∑ j : Fin N, (aZ j p) ^ 2) + ∑ j : Fin N, ∑ m : Fin M, (bZ j m p) ^ 2) ∂μs ≤
          D ^ 2 * ∫ u in (0 : ℝ)..r, φ u := by
      have h1 :
          ∫ p : ℝ≥0 × Ω,
            ((∑ j : Fin N, (aZ j p) ^ 2) + ∑ j : Fin N, ∑ m : Fin M, (bZ j m p) ^ 2) ∂μs ≤
            D ^ 2 * ∫ p : ℝ≥0 × Ω, ∑ j : Fin N, (Z p.1 p.2 j) ^ 2 ∂μs := by
        rw [← integral_const_mul]
        refine integral_mono_ae (hsum_b_int.add hsum_σ_int) (hsum_Z_int.const_mul _)
          (.of_forall fun p ↦ ?_)
        beta_reduce
        by_cases hpE : p.2 ∈ E
        · simp only [aZ, bZ, Z, hpE, ↓reduceIte]
          exact hlip.sq_sum_le p.1 (Y p.1 p.2) (X p.1 p.2)
        · simp [aZ, bZ, Z, hpE]
      have h2 :
          ∫ p : ℝ≥0 × Ω, ∑ j : Fin N, (Z p.1 p.2 j) ^ 2 ∂μs = ∫ u in (0 : ℝ)..r, φ u := by
        have hprod_j (j : Fin N) :
            ∫ p : ℝ≥0 × Ω, (Z p.1 p.2 j) ^ 2 ∂μs =
              ∫ u : ℝ≥0, ∫ ω, (Z u ω j) ^ 2 ∂P ∂(timeMeasure s) :=
          integral_prod _ (hZ_int j)
        rw [integral_finsetSum Finset.univ fun j _ ↦ hZ_int j,
          Finset.sum_congr rfl fun j _ ↦ hprod_j j,
          ← integral_finsetSum Finset.univ fun j _ ↦ (hZ_int j).integral_prod_left,
          intervalIntegral.integral_of_le hr.1, ← hs_coe, ← map_coe_timeMeasure s,
          NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
        simp only [φ, Real.toNNReal_coe]
      rwa [h2] at h1
    have hmul := mul_le_mul_of_nonneg_left hlip_prod
      (by positivity : (0 : ℝ) ≤ 3 * ((T : ℝ) + (M : ℝ)))
    have hKeq : 3 * ((T : ℝ) + (M : ℝ)) * (D ^ 2 * ∫ u in (0 : ℝ)..r, φ u) =
        K * ∫ u in (0 : ℝ)..r, φ u := by dsimp only [K]; ring
    linarith
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hK_nn hφ_ineq
    (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr le_rfl⟩
  have hZ_eq (u : ℝ≥0) (i : Fin N) :
      ∫ ω, (Z u ω i) ^ 2 ∂P = ∫ ω in E, (X u ω i - Y u ω i) ^ 2 ∂P := by
    rw [← integral_indicator hE_mΩ]
    congr 1; ext ω; by_cases hω : ω ∈ E <;> simp [Z, hω]
  have hZ₀_eq (i : Fin N) :
      ∫ ω, (Z₀ ω i) ^ 2 ∂P = ∫ ω in E, (X₀ ω i - Y₀ ω i) ^ 2 ∂P := by
    rw [← integral_indicator hE_mΩ]
    congr 1; ext ω; by_cases hω : ω ∈ E <;> simp [Z₀, hω]
  simpa only [φ, φ₀, K, Real.toNNReal_coe, hZ_eq, hZ₀_eq, sub_zero] using hgron

end ShiftedSDEAndStability

end Papers.arxiv_2409_12102

end
end

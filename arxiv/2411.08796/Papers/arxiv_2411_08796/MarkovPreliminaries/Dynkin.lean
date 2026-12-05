module

/- Source paper attribution (adapted work):
   Adapted from: Fabián Crocce and Ernesto Mordecki, "Optimal stopping for Markov processes with
   positive jumps", arXiv:2411.08796 (v1), https://arxiv.org/abs/2411.08796. Copyright (c) 2024
   Fabián Crocce and Ernesto Mordecki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import Papers.arxiv_2411_08796.MarkovPreliminaries.Basic

/-!
# Dynkin's Formula and Pathwise Hitting Without Negative Jumps

This module formalizes Section 2.5 (lines 440–455, `\eqref{eq:dynFormMarkov}`) of Fabián Crocce
and Ernesto Mordecki, *"Optimal stopping for Markov processes with positive jumps"*
(`arXiv:2411.08796v1`):

* `Papers.«arxiv-2411.08796».IsStandardMarkovProcess.lintegral_greenMeasure_eq_preTau_add_postTau`
  and `Papers.«arxiv-2411.08796».IsStandardMarkovProcess.dynkin_formula_resolvent`: strong Markov
  splitting of the α-Green measure at a stopping time `τ` and Dynkin's resolvent formula
  (`\eqref{eq:dynFormMarkov}`).
* `Papers.«arxiv-2411.08796».HasNoNegativeJumps`,
  `ProbabilityTheory.le_stoppedValue_hittingAfter_Ici_of_isRightContinuous`,
  `ProbabilityTheory.le_stoppedValue_hittingAfter_Ioi_of_isRightContinuous`,
  `Papers.«arxiv-2411.08796».HasNoNegativeJumps.hittingAfter_singleton_eq_hittingAfter_Iic`, and
  `Papers.«arxiv-2411.08796».HasNoNegativeJumps.stoppedValue_hittingAfter_singleton_eq`: pathwise
  hitting identities for càdlàg processes without negative jumps (lines 452–455).

## Source correspondence

* `crocce_mordecki_OSP_jumps.tex` (`arXiv:2411.08796v1`, Section 2,
  lines 440–455).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_08796

/-! ### 1. Dynkin's formula for α-resolvents -/

section DynkinAndPositiveJumps

private lemma dynkin_measurable_exp_neg_mul_nnreal (α : ℝ) :
    Measurable (fun t : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-α * (t : ℝ)))) :=
  ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.comp ((continuous_const (y := -α)).mul NNReal.continuous_coe)).measurable

private lemma setLIntegral_Ici_nnvolume (u : ℝ≥0) {k : ℝ≥0 → ℝ≥0∞} (hk : Measurable k) :
    ∫⁻ t in Ici u, k t ∂TauCeti.nnvolume = ∫⁻ s : ℝ≥0, k (u + s) ∂TauCeti.nnvolume := by
  let kR : ℝ → ℝ≥0∞ := fun r ↦ k r.toNNReal
  have hkR : Measurable kR := hk.comp measurable_real_toNNReal
  have hlhs : ∫⁻ t in Ici u, k t ∂TauCeti.nnvolume = ∫⁻ r in Ici (u : ℝ), kR r ∂volume := by
    have hfun (t : ℝ≥0) : (Ici u).indicator k t = ((Ici (u : ℝ)).indicator kR) (t : ℝ) := by
      by_cases ht : u ≤ t
      · rw [indicator_of_mem ht, indicator_of_mem (NNReal.coe_le_coe.mpr ht)]; simp [kR]
      · rw [indicator_of_notMem ht,
          indicator_of_notMem fun h : (u : ℝ) ≤ t ↦ ht (NNReal.coe_le_coe.mp h)]
    have hfun_eq : (fun t : ℝ≥0 ↦ (Ici u).indicator k t) =
        fun t : ℝ≥0 ↦ ((Ici (u : ℝ)).indicator kR) (t : ℝ) := funext hfun
    have hm_ind : Measurable (fun r : ℝ ↦ (Ici (u : ℝ)).indicator kR r) :=
      hkR.indicator measurableSet_Ici
    have hlm := lintegral_map hm_ind NNReal.continuous_coe.measurable (μ := TauCeti.nnvolume)
    rw [TauCeti.map_coe_nnvolume, lintegral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr (Ici_subset_Ici.mpr u.coe_nonneg)] at hlm
    rw [← lintegral_indicator measurableSet_Ici, hfun_eq]; exact hlm.symm
  have hrhs : ∫⁻ s : ℝ≥0, k (u + s) ∂TauCeti.nnvolume =
      ∫⁻ r in Ici (0 : ℝ), kR ((u : ℝ) + r) ∂volume := by
    have hfun (s : ℝ≥0) : k (u + s) = kR ((u : ℝ) + (s : ℝ)) := by simp [kR, ← NNReal.coe_add]
    have hfun_eq : (fun s : ℝ≥0 ↦ k (u + s)) = fun s : ℝ≥0 ↦ kR ((u : ℝ) + (s : ℝ)) :=
      funext hfun
    have hm_add : Measurable (fun r : ℝ ↦ kR ((u : ℝ) + r)) :=
      hkR.comp (measurable_const.add measurable_id)
    have hlm := lintegral_map hm_add NNReal.continuous_coe.measurable (μ := TauCeti.nnvolume)
    rw [TauCeti.map_coe_nnvolume] at hlm
    rw [hfun_eq]; exact hlm.symm
  rw [hlhs, hrhs, ← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici,
    ← lintegral_add_left_eq_self (fun r ↦ (Ici (u : ℝ)).indicator kR r) (u : ℝ)]
  refine lintegral_congr fun r ↦ ?_
  by_cases hr : 0 ≤ r
  · rw [indicator_of_mem (by linarith : (u : ℝ) ≤ (u : ℝ) + r), indicator_of_mem hr]
  · rw [indicator_of_notMem (by linarith : ¬ (u : ℝ) ≤ (u : ℝ) + r), indicator_of_notMem hr]

namespace IsStandardMarkovProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : ℝ → Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- **Nonnegative Markov splitting of the Green measure at a stopping time `τ`**. -/
theorem lintegral_greenMeasure_eq_preTau_add_postTau (hM : IsStandardMarkovProcess ℱ P X)
    (α : ℝ) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (x : ℝ) :
    ∫⁻ y, g y ∂(greenMeasure P X α x) =
      (∫⁻ ω, (∫⁻ t : ℝ≥0, {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}.indicator
        (fun s ↦ ENNReal.ofReal (Real.exp (-α * (s : ℝ))) * g (X s ω)) t ∂TauCeti.nnvolume)
        ∂(P x)) +
      ∫⁻ ω, ENNReal.ofReal (expNegDiscount α (τ ω)) *
        (∫⁻ y, g y ∂(greenMeasure P X α (stoppedValue X τ ω))) ∂(P x) := by
  have := hM.isProbabilityMeasure x
  let H : ℝ≥0 × Ω → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (Real.exp (-α * (p.1 : ℝ))) * g (X p.1 p.2)
  have hH_m : Measurable H :=
    ((dynkin_measurable_exp_neg_mul_nnreal α).comp measurable_fst).mul
      (hg.comp hM.measurable_uncurry)
  have hsw0 : (∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-α * (s : ℝ))) *
      (∫⁻ ω, g (X s ω) ∂(P x)) ∂TauCeti.nnvolume) =
      ∫⁻ ω, (∫⁻ t : ℝ≥0, H (t, ω) ∂TauCeti.nnvolume) ∂(P x) := by
    have h1 : (∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-α * (s : ℝ))) *
        (∫⁻ ω, g (X s ω) ∂(P x)) ∂TauCeti.nnvolume) =
        ∫⁻ s : ℝ≥0, (∫⁻ ω, H (s, ω) ∂(P x)) ∂TauCeti.nnvolume := by
      refine lintegral_congr fun s ↦ ?_
      exact (lintegral_const_mul _ (hg.comp (hM.measurable_eval s))).symm
    rw [h1]
    exact lintegral_lintegral_swap hH_m.aemeasurable
  rw [hM.lintegral_greenMeasure α x hg, hsw0]
  have hsplit_ω (ω : Ω) : (∫⁻ t : ℝ≥0, H (t, ω) ∂TauCeti.nnvolume) =
      (∫⁻ t : ℝ≥0, {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}.indicator (fun s ↦ H (s, ω)) t
        ∂TauCeti.nnvolume) +
      {ω' : Ω | τ ω' ≠ ⊤}.indicator (fun ω' ↦
        ENNReal.ofReal (expNegDiscount α (τ ω')) *
          ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-α * (s : ℝ))) *
            g (X ((τ ω').untopA + s) ω') ∂TauCeti.nnvolume) ω := by
    have hHw : Measurable (fun s : ℝ≥0 ↦ H (s, ω)) :=
      hH_m.comp (measurable_id.prodMk measurable_const)
    cases hτω : τ ω with
    | top =>
      have huniv : {s : ℝ≥0 | (s : WithTop ℝ≥0) < ⊤} = univ := by
        ext s; simp only [mem_ofPred_eq, WithTop.coe_lt_top, mem_univ]
      rw [huniv, indicator_univ, indicator_of_notMem (by simp [hτω]), add_zero]
    | coe u =>
      have hIio : {s : ℝ≥0 | (s : WithTop ℝ≥0) < (u : WithTop ℝ≥0)} = Iio u := by
        ext s; simp only [mem_ofPred_eq, WithTop.coe_lt_coe, mem_Iio]
      have hcompl : (Iio u)ᶜ = Ici u := compl_Iio
      have hadd := lintegral_add_compl (fun s ↦ H (s, ω)) (measurableSet_Iio (a := u))
        (μ := TauCeti.nnvolume)
      rw [hIio, lintegral_indicator measurableSet_Iio, ← hadd, hcompl,
        indicator_of_mem (by rw [mem_ofPred_eq, hτω]; exact WithTop.coe_ne_top),
        hτω, expNegDiscount_coe]
      congr 1
      have hu : ((u : WithTop ℝ≥0).untopA) = u := rfl
      have hm_sh : Measurable (fun s : ℝ≥0 ↦
          ENNReal.ofReal (Real.exp (-α * (s : ℝ))) * g (X (u + s) ω)) :=
        (dynkin_measurable_exp_neg_mul_nnreal α).mul
          (hg.comp (hM.measurable_uncurry.comp
            ((measurable_const.add measurable_id).prodMk measurable_const)))
      rw [hu, setLIntegral_Ici_nnvolume u hHw, ← lintegral_const_mul _ hm_sh]
      refine lintegral_congr fun s ↦ ?_
      dsimp only [H]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, NNReal.coe_add]
      congr 3; ring
  simp_rw [hsplit_ω]
  have hpre_m : Measurable (fun ω : Ω ↦
      ∫⁻ t : ℝ≥0, {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}.indicator (fun s ↦ H (s, ω)) t
        ∂TauCeti.nnvolume) :=
    (hH_m.indicator (isStoppingTime_measurableSet_lt_stopping hτ)).lintegral_prod_left'
  rw [lintegral_add_left hpre_m]
  congr 1
  rw [lintegral_indicator (hτ.measurableSpace_le _ (isStoppingTime_measurableSet_ne_top hτ))]
  have hpost_prod_m : Measurable (fun p : ℝ≥0 × Ω ↦
      ENNReal.ofReal (expNegDiscount α (τ p.2)) *
        (ENNReal.ofReal (Real.exp (-α * (p.1 : ℝ))) * g (X ((τ p.2).untopA + p.1) p.2))) := by
    have h1 : Measurable (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (expNegDiscount α (τ p.2))) :=
      (ENNReal.measurable_ofReal.comp
        ((isStoppingTime_measurable_expNegDiscount hτ α).mono hτ.measurableSpace_le le_rfl)).comp
        measurable_snd
    have h2 : Measurable (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (Real.exp (-α * (p.1 : ℝ)))) :=
      (dynkin_measurable_exp_neg_mul_nnreal α).comp measurable_fst
    have h3 := hg.comp (hM.measurable_uncurry.comp
      ((((isStoppingTime_measurable_untopA hτ).mono hτ.measurableSpace_le le_rfl).comp
        measurable_snd).add measurable_fst |>.prodMk measurable_snd))
    exact h1.mul (h2.mul h3)
  have hpull : (∫⁻ ω in {ω | τ ω ≠ ⊤}, ENNReal.ofReal (expNegDiscount α (τ ω)) *
      (∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-α * (s : ℝ))) *
        g (X ((τ ω).untopA + s) ω) ∂TauCeti.nnvolume) ∂(P x)) =
      ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-α * (s : ℝ))) *
        (∫⁻ ω in {ω | τ ω ≠ ⊤}, ENNReal.ofReal (expNegDiscount α (τ ω)) *
          g (X ((τ ω).untopA + s) ω) ∂(P x)) ∂TauCeti.nnvolume := by
    have hmul_in (ω : Ω) : ENNReal.ofReal (expNegDiscount α (τ ω)) *
        (∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-α * (s : ℝ))) *
          g (X ((τ ω).untopA + s) ω) ∂TauCeti.nnvolume) =
        ∫⁻ s : ℝ≥0, ENNReal.ofReal (expNegDiscount α (τ ω)) *
          (ENNReal.ofReal (Real.exp (-α * (s : ℝ))) *
            g (X ((τ ω).untopA + s) ω)) ∂TauCeti.nnvolume :=
      (lintegral_const_mul _ ((dynkin_measurable_exp_neg_mul_nnreal α).mul
        (hg.comp (hM.measurable_uncurry.comp
          ((measurable_const.add measurable_id).prodMk measurable_const))))).symm
    have hswap := lintegral_lintegral_swap (f := fun (s : ℝ≥0) (ω : Ω) ↦
        ENNReal.ofReal (expNegDiscount α (τ ω)) *
          (ENNReal.ofReal (Real.exp (-α * (s : ℝ))) * g (X ((τ ω).untopA + s) ω)))
      (μ := TauCeti.nnvolume) (ν := (P x).restrict {ω | τ ω ≠ ⊤})
      hpost_prod_m.aemeasurable
    simp_rw [hmul_in]
    rw [← hswap]
    refine lintegral_congr fun s ↦ ?_
    have hm_s : Measurable (fun ω : Ω ↦ ENNReal.ofReal (expNegDiscount α (τ ω)) *
        g (X ((τ ω).untopA + s) ω)) :=
      (ENNReal.measurable_ofReal.comp
        ((isStoppingTime_measurable_expNegDiscount hτ α).mono hτ.measurableSpace_le le_rfl)).mul
        (hg.comp (hM.measurable_postShift hτ s))
    rw [← lintegral_const_mul _ hm_s]
    refine setLIntegral_congr_fun
      (hτ.measurableSpace_le _ (isStoppingTime_measurableSet_ne_top hτ)) fun ω _ ↦ ?_
    ring
  rw [hpull]
  have hsm (s : ℝ≥0) := hM.lintegral_mul_postShift_eval hτ
    (ENNReal.measurable_ofReal.comp (isStoppingTime_measurable_expNegDiscount hτ α)) hg s x
  have hsm_eq : (fun s : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-α * (s : ℝ))) *
      (∫⁻ ω in {ω | τ ω ≠ ⊤}, ENNReal.ofReal (expNegDiscount α (τ ω)) *
        g (X ((τ ω).untopA + s) ω) ∂(P x))) =
      fun s : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-α * (s : ℝ))) *
        (∫⁻ ω in {ω | τ ω ≠ ⊤}, ENNReal.ofReal (expNegDiscount α (τ ω)) *
          (∫⁻ ω', g (X s ω') ∂(P (stoppedValue X τ ω))) ∂(P x)) :=
    funext fun s ↦ congrArg _ (hsm s)
  rw [hsm_eq]
  have hinner_m : Measurable (fun q : ℝ≥0 × ℝ ↦ ∫⁻ ω', g (X q.1 ω') ∂(P q.2)) := by
    have hmap_eq (q : ℝ≥0 × ℝ) :
        (∫⁻ ω', g (X q.1 ω') ∂(P q.2)) = ∫⁻ y, g y ∂(Measure.map (X q.1) (P q.2)) :=
      (lintegral_map hg (hM.measurable_eval q.1)).symm
    simp_rw [hmap_eq]
    exact (Measure.measurable_lintegral hg).comp hM.measurable_transition_kernel
  have hback_m : Measurable (fun p : ℝ≥0 × Ω ↦
      ENNReal.ofReal (expNegDiscount α (τ p.2)) *
        (ENNReal.ofReal (Real.exp (-α * (p.1 : ℝ))) *
          ∫⁻ ω', g (X p.1 ω') ∂(P (stoppedValue X τ p.2)))) := by
    have h1 : Measurable (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (expNegDiscount α (τ p.2))) :=
      (ENNReal.measurable_ofReal.comp
        ((isStoppingTime_measurable_expNegDiscount hτ α).mono hτ.measurableSpace_le le_rfl)).comp
        measurable_snd
    have h2 : Measurable (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (Real.exp (-α * (p.1 : ℝ)))) :=
      (dynkin_measurable_exp_neg_mul_nnreal α).comp measurable_fst
    have hstop_m : Measurable (stoppedValue X τ) :=
      (hM.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl
    exact h1.mul (h2.mul (hinner_m.comp (measurable_fst.prodMk (hstop_m.comp measurable_snd))))
  have hswapped : (∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-α * (s : ℝ))) *
      (∫⁻ ω in {ω | τ ω ≠ ⊤}, ENNReal.ofReal (expNegDiscount α (τ ω)) *
        (∫⁻ ω', g (X s ω') ∂(P (stoppedValue X τ ω))) ∂(P x)) ∂TauCeti.nnvolume) =
      ∫⁻ ω in {ω | τ ω ≠ ⊤}, ENNReal.ofReal (expNegDiscount α (τ ω)) *
        (∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-α * (s : ℝ))) *
          (∫⁻ ω', g (X s ω') ∂(P (stoppedValue X τ ω))) ∂TauCeti.nnvolume) ∂(P x) := by
    have hres_s (s : ℝ≥0) : ENNReal.ofReal (Real.exp (-α * (s : ℝ))) *
        (∫⁻ ω in {ω | τ ω ≠ ⊤}, ENNReal.ofReal (expNegDiscount α (τ ω)) *
          (∫⁻ ω', g (X s ω') ∂(P (stoppedValue X τ ω))) ∂(P x)) =
        ∫⁻ ω in {ω | τ ω ≠ ⊤}, ENNReal.ofReal (expNegDiscount α (τ ω)) *
          (ENNReal.ofReal (Real.exp (-α * (s : ℝ))) *
            (∫⁻ ω', g (X s ω') ∂(P (stoppedValue X τ ω)))) ∂(P x) := by
      have hm_ω : Measurable (fun ω : Ω ↦ ENNReal.ofReal (expNegDiscount α (τ ω)) *
          (∫⁻ ω', g (X s ω') ∂(P (stoppedValue X τ ω)))) :=
        (ENNReal.measurable_ofReal.comp
          ((isStoppingTime_measurable_expNegDiscount hτ α).mono hτ.measurableSpace_le le_rfl)).mul
          (hinner_m.comp (measurable_const.prodMk
            ((hM.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl)))
      rw [← lintegral_const_mul _ hm_ω]
      refine setLIntegral_congr_fun
        (hτ.measurableSpace_le _ (isStoppingTime_measurableSet_ne_top hτ)) fun ω _ ↦ ?_
      ring
    simp_rw [hres_s]
    rw [lintegral_lintegral_swap hback_m.aemeasurable]
    refine setLIntegral_congr_fun
      (hτ.measurableSpace_le _ (isStoppingTime_measurableSet_ne_top hτ)) fun ω _ ↦ ?_
    exact lintegral_const_mul _ ((dynkin_measurable_exp_neg_mul_nnreal α).mul
      (hinner_m.comp (measurable_id.prodMk measurable_const)))
  rw [hswapped]
  have hcongr : ∀ ω ∈ {ω | τ ω ≠ ⊤}, ENNReal.ofReal (expNegDiscount α (τ ω)) *
      (∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-α * (s : ℝ))) *
        (∫⁻ ω', g (X s ω') ∂(P (stoppedValue X τ ω))) ∂TauCeti.nnvolume) =
      ENNReal.ofReal (expNegDiscount α (τ ω)) *
        (∫⁻ y, g y ∂(greenMeasure P X α (stoppedValue X τ ω))) := fun ω _ ↦ by
    rw [hM.lintegral_greenMeasure α (stoppedValue X τ ω) hg]
  rw [setLIntegral_congr_fun
      (hτ.measurableSpace_le _ (isStoppingTime_measurableSet_ne_top hτ)) hcongr,
    ← lintegral_indicator (hτ.measurableSpace_le _ (isStoppingTime_measurableSet_ne_top hτ))]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : τ ω ≠ ⊤
  · rw [indicator_of_mem hω]
  · rw [indicator_of_notMem hω, not_not.mp hω, expNegDiscount_top, ENNReal.ofReal_zero, zero_mul]

/-- **Dynkin's formula for α-resolvents (`\eqref{eq:dynFormMarkov}`, line 442)**. -/
theorem dynkin_formula_resolvent (hM : IsStandardMarkovProcess ℱ P X) {α : ℝ} (hα : 0 < α)
    {h : ℝ → ℝ} (hh : Measurable h)
    (hint : ∀ y : ℝ, Integrable h (greenMeasure P X α y))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (x : ℝ) :
    let f : ℝ → ℝ := fun y ↦ ∫ z, h z ∂(greenMeasure P X α y)
    f x = (∫ ω, (∫ t : ℝ≥0, {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}.indicator
        (fun s ↦ Real.exp (-α * (s : ℝ)) * h (X s ω)) t ∂TauCeti.nnvolume) ∂(P x)) +
      (∫ ω, expNegDiscount α (τ ω) * f (stoppedValue X τ ω) ∂(P x)) := by
  intro f
  have := hM.isProbabilityMeasure x
  have hsplit_abs := hM.lintegral_greenMeasure_eq_preTau_add_postTau α hτ
    (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hh)) x
  have hfin_lhs : (∫⁻ z, ENNReal.ofReal |h z| ∂(greenMeasure P X α x)) < ⊤ := by
    have hi := (hint x).2
    rw [hasFiniteIntegral_iff_eNorm] at hi
    simpa only [Real.eNorm_eq_ofReal_abs] using hi
  have hfin_pre : (∫⁻ ω, (∫⁻ t : ℝ≥0, {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}.indicator
      (fun s ↦ ENNReal.ofReal (Real.exp (-α * (s : ℝ))) * ENNReal.ofReal |h (X s ω)|) t
      ∂TauCeti.nnvolume) ∂(P x)) < ⊤ :=
    (le_add_right le_rfl |>.trans_eq hsplit_abs.symm).trans_lt hfin_lhs
  have hfin_post : (∫⁻ ω, ENNReal.ofReal (expNegDiscount α (τ ω)) *
      (∫⁻ z, ENNReal.ofReal |h z| ∂(greenMeasure P X α (stoppedValue X τ ω))) ∂(P x)) < ⊤ :=
    (le_add_left le_rfl |>.trans_eq hsplit_abs.symm).trans_lt hfin_lhs
  let F : ℝ → ℝ := fun y ↦ max (h y) 0
  let G : ℝ → ℝ := fun y ↦ max (-h y) 0
  have hF_m : Measurable F := hh.max measurable_const
  have hG_m : Measurable G := hh.neg.max measurable_const
  have hF_nn (y : ℝ) : 0 ≤ F y := le_max_right _ _
  have hG_nn (y : ℝ) : 0 ≤ G y := le_max_right _ _
  have hFG_sub (y : ℝ) : h y = F y - G y := by
    by_cases hy : 0 ≤ h y
    · simp [F, G, hy]
    · have hlt : h y < 0 := not_le.mp hy
      simp [F, G, hlt.le]
  have hF_le (y : ℝ) : F y ≤ |h y| := max_le (le_abs_self _) (abs_nonneg _)
  have hG_le (y : ℝ) : G y ≤ |h y| := max_le (neg_le_abs _) (abs_nonneg _)
  have hsplit_nn {u : ℝ → ℝ} (hu_m : Measurable u) (hu_nn : ∀ y, 0 ≤ u y)
      (hu_le : ∀ y, u y ≤ |h y|) :
      (∫ z, u z ∂(greenMeasure P X α x)) =
        (∫ ω, (∫ t : ℝ≥0, {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}.indicator
          (fun s ↦ Real.exp (-α * (s : ℝ)) * u (X s ω)) t ∂TauCeti.nnvolume) ∂(P x)) +
        (∫ ω, expNegDiscount α (τ ω) * (∫ z, u z ∂(greenMeasure P X α (stoppedValue X τ ω)))
          ∂(P x)) := by
    have hu_int (y : ℝ) : Integrable u (greenMeasure P X α y) :=
      (hint y).mono hu_m.aestronglyMeasurable (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (hu_nn z), Real.norm_eq_abs]; exact hu_le z)
    have hsp := hM.lintegral_greenMeasure_eq_preTau_add_postTau α hτ
      (ENNReal.measurable_ofReal.comp hu_m) x
    have hl_fin : (∫⁻ z, ENNReal.ofReal (u z) ∂(greenMeasure P X α x)) < ⊤ :=
      lt_of_le_of_lt (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hu_le z)) hfin_lhs
    have hpre_fin : (∫⁻ ω, (∫⁻ t : ℝ≥0, {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}.indicator
        (fun s ↦ ENNReal.ofReal (Real.exp (-α * (s : ℝ))) * ENNReal.ofReal (u (X s ω))) t
        ∂TauCeti.nnvolume) ∂(P x)) < ⊤ :=
      (le_add_right le_rfl |>.trans_eq hsp.symm).trans_lt hl_fin
    have hpost_fin : (∫⁻ ω, ENNReal.ofReal (expNegDiscount α (τ ω)) *
        (∫⁻ z, ENNReal.ofReal (u z) ∂(greenMeasure P X α (stoppedValue X τ ω))) ∂(P x)) < ⊤ :=
      (le_add_left le_rfl |>.trans_eq hsp.symm).trans_lt hl_fin
    have hpre_ae : ∀ᵐ ω ∂(P x), (∫⁻ t : ℝ≥0, {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}.indicator
        (fun s ↦ ENNReal.ofReal (Real.exp (-α * (s : ℝ))) * ENNReal.ofReal (u (X s ω))) t
        ∂TauCeti.nnvolume) < ⊤ :=
      ae_lt_top ((((dynkin_measurable_exp_neg_mul_nnreal α).comp measurable_fst).mul
        ((ENNReal.measurable_ofReal.comp hu_m).comp hM.measurable_uncurry)).indicator
          (isStoppingTime_measurableSet_lt_stopping hτ) |>.lintegral_prod_left') hpre_fin.ne
    have hpre_prod_int : Integrable (fun p : ℝ≥0 × Ω ↦
        {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ p.2}.indicator
          (fun s ↦ Real.exp (-α * (s : ℝ)) * u (X s p.2)) p.1)
        (TauCeti.nnvolume.prod (P x)) := by
      have hm_p : Measurable (fun p : ℝ≥0 × Ω ↦
          {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ p.2}.indicator
            (fun s ↦ Real.exp (-α * (s : ℝ)) * u (X s p.2)) p.1) :=
        (((Real.continuous_exp.comp ((continuous_const (y := -α)).mul
          NNReal.continuous_coe)).measurable.comp measurable_fst).mul
          (hu_m.comp hM.measurable_uncurry)).indicator
          (isStoppingTime_measurableSet_lt_stopping hτ)
      refine ⟨hm_p.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm
        (fun p : ℝ≥0 × Ω ↦ ‖{s : ℝ≥0 | (s : WithTop ℝ≥0) < τ p.2}.indicator
          (fun s ↦ Real.exp (-α * (s : ℝ)) * u (X s p.2)) p.1‖ₑ)
        hm_p.eNorm.aemeasurable]
      have heq : (∫⁻ ω, (∫⁻ t : ℝ≥0,
          ‖{s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}.indicator
            (fun s ↦ Real.exp (-α * (s : ℝ)) * u (X s ω)) t‖ₑ ∂TauCeti.nnvolume) ∂(P x)) =
          ∫⁻ ω, (∫⁻ t : ℝ≥0, {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}.indicator
            (fun s ↦ ENNReal.ofReal (Real.exp (-α * (s : ℝ))) * ENNReal.ofReal (u (X s ω))) t
            ∂TauCeti.nnvolume) ∂(P x) := by
        refine lintegral_congr fun ω ↦ lintegral_congr fun t ↦ ?_
        by_cases ht : (t : WithTop ℝ≥0) < τ ω
        · rw [indicator_of_mem ht, indicator_of_mem ht, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hu_nn _)),
            ENNReal.ofReal_mul (Real.exp_pos _).le]
        · rw [indicator_of_notMem ht, indicator_of_notMem ht, eNorm_zero]
      rw [heq]; exact hpre_fin
    have hl_toReal : (∫ z, u z ∂(greenMeasure P X α x)) =
        (∫⁻ z, ENNReal.ofReal (u z) ∂(greenMeasure P X α x)).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu_nn) hu_m.aestronglyMeasurable
    have hpre_toReal : (∫ ω, (∫ t : ℝ≥0, {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}.indicator
        (fun s ↦ Real.exp (-α * (s : ℝ)) * u (X s ω)) t ∂TauCeti.nnvolume) ∂(P x)) =
        (∫⁻ ω, (∫⁻ t : ℝ≥0, {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}.indicator
          (fun s ↦ ENNReal.ofReal (Real.exp (-α * (s : ℝ))) * ENNReal.ofReal (u (X s ω))) t
          ∂TauCeti.nnvolume) ∂(P x)).toReal := by
      have h1 := hpre_prod_int.integral_prod_right
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ integral_nonneg fun t ↦
          indicator_nonneg (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (hu_nn _)) t)
          h1.aestronglyMeasurable]
      congr 1; refine lintegral_congr_ae (hpre_ae.mono fun ω hω ↦ ?_)
      have h_slice : Integrable (fun t : ℝ≥0 ↦ {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}.indicator
          (fun s ↦ Real.exp (-α * (s : ℝ)) * u (X s ω)) t) TauCeti.nnvolume := by
        refine ⟨(((Real.continuous_exp.comp ((continuous_const (y := -α)).mul
            NNReal.continuous_coe)).measurable.mul (hu_m.comp (hM.measurable_uncurry.comp
            (measurable_id.prodMk measurable_const)))).indicator
            (isStoppingTime_measurableSet_lt_stopping_slice hτ ω)).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) hω
        by_cases ht : (t : WithTop ℝ≥0) < τ ω
        · rw [indicator_of_mem ht, indicator_of_mem ht, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hu_nn _)),
            ENNReal.ofReal_mul (Real.exp_pos _).le]
        · rw [indicator_of_notMem ht, indicator_of_notMem ht, eNorm_zero]
      have heq_f := ofReal_integral_eq_lintegral_ofReal h_slice (ae_of_all _ fun t ↦
        indicator_nonneg (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (hu_nn _)) t)
      change ENNReal.ofReal (∫ t : ℝ≥0, {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}.indicator
          (fun s ↦ Real.exp (-α * (s : ℝ)) * u (X s ω)) t ∂TauCeti.nnvolume) = _
      rw [heq_f]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : (t : WithTop ℝ≥0) < τ ω
      · rw [indicator_of_mem ht, indicator_of_mem ht, ENNReal.ofReal_mul (Real.exp_pos _).le]
      · rw [indicator_of_notMem ht, indicator_of_notMem ht, ENNReal.ofReal_zero]
    have hpost_toReal : (∫ ω, expNegDiscount α (τ ω) *
        (∫ z, u z ∂(greenMeasure P X α (stoppedValue X τ ω))) ∂(P x)) =
        (∫⁻ ω, ENNReal.ofReal (expNegDiscount α (τ ω)) *
          (∫⁻ z, ENNReal.ofReal (u z)
            ∂(greenMeasure P X α (stoppedValue X τ ω))) ∂(P x)).toReal := by
      have hfu_m : Measurable (fun y ↦ ∫ z, u z ∂(greenMeasure P X α y)) :=
        hM.measurable_integral_greenMeasure hα hu_m
      have hstop_m : Measurable (stoppedValue X τ) :=
        (hM.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl
      have hprod_m : Measurable (fun ω ↦
          expNegDiscount α (τ ω) * ∫ z, u z ∂(greenMeasure P X α (stoppedValue X τ ω))) :=
        ((isStoppingTime_measurable_expNegDiscount hτ α).mono hτ.measurableSpace_le le_rfl).mul
          (hfu_m.comp hstop_m)
      rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun ω ↦ mul_nonneg (expNegDiscount_nonneg α _) (integral_nonneg hu_nn))
        hprod_m.aestronglyMeasurable]
      congr 1; refine lintegral_congr fun ω ↦ ?_
      rw [ENNReal.ofReal_mul (expNegDiscount_nonneg α _)]
      congr 1
      have hgu : (∫ z, u z ∂(greenMeasure P X α (stoppedValue X τ ω))) =
          (∫⁻ z, ENNReal.ofReal (u z) ∂(greenMeasure P X α (stoppedValue X τ ω))).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu_nn) hu_m.aestronglyMeasurable
      have hgu_fin : (∫⁻ z, ENNReal.ofReal (u z)
          ∂(greenMeasure P X α (stoppedValue X τ ω))) < ⊤ := by
        have hi := (hu_int (stoppedValue X τ ω)).2
        rw [hasFiniteIntegral_iff_eNorm] at hi
        simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hu_nn _)] using hi
      rw [hgu, ENNReal.ofReal_toReal hgu_fin.ne]
    rw [hl_toReal, hpre_toReal, hpost_toReal]
    have hsp' : (∫⁻ z, ENNReal.ofReal (u z) ∂greenMeasure P X α x) =
        (∫⁻ ω, (∫⁻ t : ℝ≥0, {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}.indicator
          (fun s ↦ ENNReal.ofReal (Real.exp (-α * (s : ℝ))) * ENNReal.ofReal (u (X s ω))) t
          ∂TauCeti.nnvolume) ∂(P x)) +
        ∫⁻ ω, ENNReal.ofReal (expNegDiscount α (τ ω)) *
          (∫⁻ z, ENNReal.ofReal (u z) ∂(greenMeasure P X α (stoppedValue X τ ω))) ∂(P x) := hsp
    rw [hsp', ENNReal.toReal_add hpre_fin.ne hpost_fin.ne]
  have hF_eq := hsplit_nn hF_m hF_nn hF_le
  have hG_eq := hsplit_nn hG_m hG_nn hG_le
  have hf_sub (y : ℝ) : f y = (∫ z, F z ∂(greenMeasure P X α y)) -
      ∫ z, G z ∂(greenMeasure P X α y) := by
    have hFi : Integrable F (greenMeasure P X α y) :=
      (hint y).mono hF_m.aestronglyMeasurable (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (hF_nn z), Real.norm_eq_abs]; exact hF_le z)
    have hGi : Integrable G (greenMeasure P X α y) :=
      (hint y).mono hG_m.aestronglyMeasurable (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (hG_nn z), Real.norm_eq_abs]; exact hG_le z)
    rw [← integral_sub hFi hGi]
    exact integral_congr_ae (ae_of_all _ fun z ↦ hFG_sub z)
  have hpre_int {u : ℝ → ℝ} (hu_m : Measurable u) (hu_nn : ∀ y, 0 ≤ u y)
      (hu_le : ∀ y, u y ≤ |h y|) :
      Integrable (fun ω ↦ ∫ t : ℝ≥0, {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}.indicator
          (fun s ↦ Real.exp (-α * (s : ℝ)) * u (X s ω)) t ∂TauCeti.nnvolume) (P x) := by
    have hm_p : Measurable (fun p : ℝ≥0 × Ω ↦
        {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ p.2}.indicator
          (fun s ↦ Real.exp (-α * (s : ℝ)) * u (X s p.2)) p.1) :=
      (((Real.continuous_exp.comp ((continuous_const (y := -α)).mul
        NNReal.continuous_coe)).measurable.comp measurable_fst).mul
        (hu_m.comp hM.measurable_uncurry)).indicator
        (isStoppingTime_measurableSet_lt_stopping hτ)
    have hp : Integrable (fun p : ℝ≥0 × Ω ↦
        {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ p.2}.indicator
          (fun s ↦ Real.exp (-α * (s : ℝ)) * u (X s p.2)) p.1)
        (TauCeti.nnvolume.prod (P x)) := by
      refine ⟨hm_p.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm
        (fun p : ℝ≥0 × Ω ↦ ‖{s : ℝ≥0 | (s : WithTop ℝ≥0) < τ p.2}.indicator
          (fun s ↦ Real.exp (-α * (s : ℝ)) * u (X s p.2)) p.1‖ₑ)
        hm_p.eNorm.aemeasurable]
      refine lt_of_le_of_lt (lintegral_mono fun ω ↦ lintegral_mono fun t ↦ ?_) hfin_pre
      by_cases ht : (t : WithTop ℝ≥0) < τ ω
      · rw [indicator_of_mem ht, indicator_of_mem ht, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hu_nn _)),
          ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hu_le _)) bot_le
      · rw [indicator_of_notMem ht, indicator_of_notMem ht, eNorm_zero]
    exact hp.integral_prod_right
  have hpost_int {u : ℝ → ℝ} (hu_m : Measurable u) (hu_nn : ∀ y, 0 ≤ u y)
      (hu_le : ∀ y, u y ≤ |h y|) :
      Integrable (fun ω ↦ expNegDiscount α (τ ω) *
        ∫ z, u z ∂(greenMeasure P X α (stoppedValue X τ ω))) (P x) := by
    have hfu_m : Measurable (fun y ↦ ∫ z, u z ∂(greenMeasure P X α y)) :=
      hM.measurable_integral_greenMeasure hα hu_m
    have hstop_m : Measurable (stoppedValue X τ) :=
      (hM.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl
    have hprod_m : Measurable (fun ω ↦
        expNegDiscount α (τ ω) * ∫ z, u z ∂(greenMeasure P X α (stoppedValue X τ ω))) :=
      ((isStoppingTime_measurable_expNegDiscount hτ α).mono hτ.measurableSpace_le le_rfl).mul
        (hfu_m.comp hstop_m)
    refine ⟨hprod_m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hfin_post
    rw [Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (mul_nonneg (expNegDiscount_nonneg α _) (integral_nonneg hu_nn)),
      ENNReal.ofReal_mul (expNegDiscount_nonneg α _)]
    refine mul_le_mul_of_nonneg_left ?_ bot_le
    have hgu : (∫ z, u z ∂(greenMeasure P X α (stoppedValue X τ ω))) =
        (∫⁻ z, ENNReal.ofReal (u z) ∂(greenMeasure P X α (stoppedValue X τ ω))).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu_nn) hu_m.aestronglyMeasurable
    rw [hgu]
    exact ENNReal.ofReal_toReal_le.trans
      (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hu_le z))
  have hpre_F := hpre_int hF_m hF_nn hF_le
  have hpre_G := hpre_int hG_m hG_nn hG_le
  have hpost_F := hpost_int hF_m hF_nn hF_le
  have hpost_G := hpost_int hG_m hG_nn hG_le
  have hpre_ae_eq : ∀ᵐ ω ∂(P x),
      (∫ t : ℝ≥0, {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}.indicator
          (fun s ↦ Real.exp (-α * (s : ℝ)) * h (X s ω)) t ∂TauCeti.nnvolume) =
        (∫ t : ℝ≥0, {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}.indicator
            (fun s ↦ Real.exp (-α * (s : ℝ)) * F (X s ω)) t ∂TauCeti.nnvolume) -
          (∫ t : ℝ≥0, {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}.indicator
            (fun s ↦ Real.exp (-α * (s : ℝ)) * G (X s ω)) t ∂TauCeti.nnvolume) := by
    have hae_fin : ∀ᵐ ω ∂(P x), (∫⁻ t : ℝ≥0, {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}.indicator
        (fun s ↦ ENNReal.ofReal (Real.exp (-α * (s : ℝ))) * ENNReal.ofReal |h (X s ω)|) t
        ∂TauCeti.nnvolume) < ⊤ :=
      ae_lt_top ((((dynkin_measurable_exp_neg_mul_nnreal α).comp measurable_fst).mul
        ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hh)).comp
          hM.measurable_uncurry)).indicator
            (isStoppingTime_measurableSet_lt_stopping hτ) |>.lintegral_prod_left')
        hfin_pre.ne
    filter_upwards [hae_fin] with ω hω
    have hi_slice {u : ℝ → ℝ} (hu_m : Measurable u) (hu_le : ∀ y, |u y| ≤ |h y|) :
        Integrable (fun t : ℝ≥0 ↦ {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω}.indicator
          (fun s ↦ Real.exp (-α * (s : ℝ)) * u (X s ω)) t) TauCeti.nnvolume := by
      refine ⟨(((Real.continuous_exp.comp ((continuous_const (y := -α)).mul
          NNReal.continuous_coe)).measurable.mul (hu_m.comp (hM.measurable_uncurry.comp
          (measurable_id.prodMk measurable_const)))).indicator
          (isStoppingTime_measurableSet_lt_stopping_slice hτ ω)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) hω
      by_cases ht : (t : WithTop ℝ≥0) < τ ω
      · rw [indicator_of_mem ht, indicator_of_mem ht, Real.eNorm_eq_ofReal_abs, abs_mul,
          abs_of_pos (Real.exp_pos _), ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hu_le _)) bot_le
      · rw [indicator_of_notMem ht, indicator_of_notMem ht, eNorm_zero]
    rw [← integral_sub
      (hi_slice hF_m fun y ↦ by rw [abs_of_nonneg (hF_nn y)]; exact hF_le y)
      (hi_slice hG_m fun y ↦ by rw [abs_of_nonneg (hG_nn y)]; exact hG_le y)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht : (t : WithTop ℝ≥0) < τ ω
    · have ht_mem : t ∈ {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω} := ht
      simp only [indicator_of_mem ht_mem]; rw [hFG_sub (X t ω)]; ring
    · have ht_nmem : t ∉ {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ ω} := ht
      simp only [indicator_of_notMem ht_nmem, sub_self]
  have hpost_ae_eq : (fun ω ↦ expNegDiscount α (τ ω) * f (stoppedValue X τ ω)) =
      fun ω ↦ expNegDiscount α (τ ω) * (∫ z, F z ∂(greenMeasure P X α (stoppedValue X τ ω))) -
        expNegDiscount α (τ ω) * (∫ z, G z ∂(greenMeasure P X α (stoppedValue X τ ω))) := by
    ext ω; rw [hf_sub (stoppedValue X τ ω)]; ring
  rw [hf_sub x, hF_eq, hG_eq, integral_congr_ae hpre_ae_eq, integral_sub hpre_F hpre_G,
    hpost_ae_eq, integral_sub hpost_F hpost_G]
  ring

end IsStandardMarkovProcess

/-! ### 2. Pathwise hitting identities without negative jumps (`lines 452–455`) -/

/-- **No negative jumps** (lines 452–455): every sample path `t ↦ X t ω` is càdlàg and satisfies
`X_{t-} ≤ X_t` at all positive times `t > 0`, i.e., `IsSpectrallyPositivePath` on `[0, ∞)`. -/
def HasNoNegativeJumps {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ ω : Ω, IsSpectrallyPositivePath (fun t : ℝ ↦ X t.toNNReal ω)

theorem hasNoNegativeJumps_def {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) :
    HasNoNegativeJumps X ↔
      ∀ ω : Ω, IsSpectrallyPositivePath (fun t : ℝ ↦ X t.toNNReal ω) := Iff.rfl

@[simp, grind =] theorem hasNoNegativeJumps_iff {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} :
    HasNoNegativeJumps X ↔
      ∀ ω : Ω, IsSpectrallyPositivePath (fun t : ℝ ↦ X t.toNNReal ω) := Iff.rfl

theorem HasNoNegativeJumps.isCadlag {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} (hJ : HasNoNegativeJumps X)
    (ω : Ω) : IsCadlag (fun t : ℝ≥0 ↦ X t ω) := by
  simpa only [Real.toNNReal_coe] using (hJ ω).1

theorem HasNoNegativeJumps.leftLim_le {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} (hJ : HasNoNegativeJumps X)
    (ω : Ω) {t : ℝ} (ht : 0 < t) :
    pathLeftLim (fun s : ℝ ↦ X s.toNNReal ω) t ≤ X t.toNNReal ω :=
  (hJ ω).2 ht

private lemma stoppedValue_hittingAfter_mem_closure {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hrc : IsRightContinuous (fun t : ℝ≥0 ↦ X t ω)) {S : Set ℝ} {a : ℝ≥0}
    (hfin : hittingAfter X S a ω ≠ ⊤) :
    stoppedValue X (hittingAfter X S a) ω ∈ closure S := by
  obtain ⟨u, hu_eq⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hstop : stoppedValue X (hittingAfter X S a) ω = X u ω := by
    change X (hittingAfter X S a ω).untopA ω = X u ω
    rw [← hu_eq]; rfl
  rw [hstop, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hrc u) ε hε
  have hlt : hittingAfter X S a ω < ((u + δ.toNNReal : ℝ≥0) : WithTop ℝ≥0) := by
    rw [← hu_eq, WithTop.coe_lt_coe]
    exact lt_add_of_pos_right u (Real.toNNReal_pos.mpr hδ_pos)
  obtain ⟨s, ⟨has, hs_lt⟩, hs_mem⟩ := hittingAfter_lt_iff.mp hlt
  have hus : u ≤ s := by
    by_contra hsu
    exact (WithTop.coe_lt_coe.mpr (not_le.mp hsu)).not_ge
      (hu_eq ▸ hittingAfter_le_of_mem has hs_mem)
  refine ⟨X s ω, hs_mem, ?_⟩
  rcases eq_or_lt_of_le hus with rfl | hus_lt
  · simpa [dist_self] using hε
  · have hdist : dist s u < δ := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hus_lt.le))]
      have h1 : (s : ℝ) < ((u + δ.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.mpr hs_lt
      rw [NNReal.coe_add, Real.coe_toNNReal δ hδ_pos.le] at h1
      linarith
    rw [dist_comm]
    exact hδ hus_lt hdist

theorem le_stoppedValue_hittingAfter_Ici_of_isRightContinuous {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    {ω : Ω} (hrc : IsRightContinuous (fun t : ℝ≥0 ↦ X t ω)) {xStar : ℝ} {a : ℝ≥0}
    (hfin : hittingAfter X (Ici xStar) a ω ≠ ⊤) :
    xStar ≤ stoppedValue X (hittingAfter X (Ici xStar) a) ω := by
  have hmem := stoppedValue_hittingAfter_mem_closure hrc hfin
  rwa [isClosed_Ici.closure_eq] at hmem

theorem le_stoppedValue_hittingAfter_Ioi_of_isRightContinuous {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    {ω : Ω} (hrc : IsRightContinuous (fun t : ℝ≥0 ↦ X t ω)) {xStar : ℝ} {a : ℝ≥0}
    (hfin : hittingAfter X (Ioi xStar) a ω ≠ ⊤) :
    xStar ≤ stoppedValue X (hittingAfter X (Ioi xStar) a) ω := by
  have hmem := stoppedValue_hittingAfter_mem_closure hrc hfin
  rwa [closure_Ioi] at hmem

theorem HasNoNegativeJumps.hittingAfter_singleton_eq_hittingAfter_Iic {Ω : Type*}
    {X : ℝ≥0 → Ω → ℝ} (hJ : HasNoNegativeJumps X) (ω : Ω) {z : ℝ} (hz : z < X 0 ω) :
    hittingAfter X {z} 0 ω = hittingAfter X (Iic z) 0 ω := by
  refine le_antisymm ?_
    (hittingAfter_apply_anti X 0 ω (singleton_subset_iff.mpr (mem_Iic.mpr le_rfl)))
  by_cases htop : hittingAfter X (Iic z) 0 ω = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨u, hu_eq⟩ := WithTop.ne_top_iff_exists.mp htop
    have hu_mem : X u ω ≤ z := by
      have hmem := stoppedValue_hittingAfter_mem_closure (hJ.isCadlag ω).isRightContinuous htop
      rw [isClosed_Iic.closure_eq] at hmem
      have hstop : stoppedValue X (hittingAfter X (Iic z) 0) ω = X u ω := by
        change X (hittingAfter X (Iic z) 0 ω).untopA ω = X u ω
        rw [← hu_eq]; rfl
      rwa [← hstop]
    have h0u : (0 : ℝ≥0) < u := by
      by_contra h0
      have hu0 : u = 0 := le_antisymm (not_lt.mp h0) zero_le
      subst hu0; exact hz.not_ge hu_mem
    have hll : pathLeftLim (fun s : ℝ ↦ X s.toNNReal ω) (u : ℝ) ≤ X u ω := by
      simpa only [Real.toNNReal_coe] using hJ.leftLim_le ω (NNReal.coe_pos.mpr h0u)
    have hz_ll : z ≤ pathLeftLim (fun s : ℝ ↦ X s.toNNReal ω) (u : ℝ) := by
      refine ge_of_tendsto (tendsto_pathLeftLim (hJ ω).1 (NNReal.coe_pos.mpr h0u)) ?_
      filter_upwards [Ioo_mem_nhdsLT (NNReal.coe_pos.mpr h0u)] with s hs
      have hslt : (s.toNNReal : WithTop ℝ≥0) < hittingAfter X (Iic z) 0 ω := by
        rw [← hu_eq, WithTop.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal s hs.1.le]
        exact hs.2
      exact (not_le.mp (notMem_of_lt_hittingAfter hslt bot_le)).le
    have hXuz : X u ω = z := le_antisymm hu_mem (hz_ll.trans hll)
    rw [← hu_eq]
    exact hittingAfter_le_of_mem bot_le hXuz

theorem HasNoNegativeJumps.stoppedValue_hittingAfter_singleton_eq {Ω : Type*}
    {X : ℝ≥0 → Ω → ℝ} (hJ : HasNoNegativeJumps X) (ω : Ω) {z : ℝ}
    (hfin : hittingAfter X {z} 0 ω ≠ ⊤) :
    stoppedValue X (hittingAfter X {z} 0) ω = z := by
  have hmem := stoppedValue_hittingAfter_mem_closure (hJ.isCadlag ω).isRightContinuous hfin
  rwa [closure_singleton] at hmem

end DynkinAndPositiveJumps

end Papers.arxiv_2411_08796
